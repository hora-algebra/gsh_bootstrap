module

public import GSH.GuardScale.Reads

@[expose] public section

/-!
The actual digit map for a projected block. The physical
stride already contains the fine order and the lower
calibrated phase. There are no omitted tuples in this part.
-/
set_option autoImplicit false
namespace GSH.GuardScale
noncomputable section
open Classical GuardBook
variable {F Q x y z a b n d t v m k α β : Int}
open Pack
variable {A P R : Type} {w : Schema A P R} {j : Stages.Part}
    {N : Int}


structure Window (w : Schema A P R) (j : Stages.Part) (N : Int) where
  stride : Int
  pos : 0<stride
  divides : stride*(w.block j).size∣N

namespace Window
abbrev Cell (j : Stages.Part) (A P R : Type) := Vec (Place A P R j.T)

variable (W : Window w j N)
abbrev block (_ : Window w j N) := w.block j
abbrev order (_ : Window w j N) := (w.block j).size
def value (x : Int) := (x/W.stride)%W.order
def digits (x : Int) := W.block.dec (W.value x)
def element (x : Int) (l : Cell j A P R) :=
    W.block.range l ∧ Reads W.stride W.order x (W.block.enc l)

theorem legal (x : Int) : Digit W.order (W.value x) := Ordinary.rem W.block.sp _
theorem genuine (x : Int) : W.element x (W.digits x) := by
  have u : W.block.ok (W.digits x) := W.block.reading _
  refine ⟨fun i => Stages.basic_signed (u i),?_⟩
  rw [digits,W.block.calculate (W.legal x)]
  exact ⟨x%W.stride,x/W.stride/W.order,lower (Ordinary.rem W.pos x),
    by rw [value,Int.emod_add_mul_ediv,Int.emod_add_mul_ediv]⟩

theorem stable {l r : Cell j A P R} (v : W.element x l)
    (u : W.element y r) (h : Near N (x+y) z (300*W.stride)) :
    ∀ i, Near w.b (W.digits z i) (l i+r i) 302 := by
  have s := Reads.bounded W.pos v.2 u.2 (h.reduce W.divides)
  have c : Close W.order 302 (W.block.enc l+W.block.enc r) (W.value z) := by
    unfold value Close;rw [Int.emod_emod];exact s
  exact fun i => Stages.to_carry (W.block.nearby (δ:=302) (by decide) v.1 u.1 c i)

theorem exact {l r : Cell j A P R} {m : Key A P R j.T}
    (u : m.Left w.toScale l) (v : m.Right w.toScale r)
    (sum : W.value z=(W.block.enc l+W.block.enc r)%W.order) :
    valSum l r=W.digits z := by
  have t : W.block.ok (valSum l r) := united u v
  exact (W.block.exact t (n:=W.value z) (by
    rw [LowPulse.Block.add,←sum,value,Int.emod_emod])).symm

end Window
end
end GSH.GuardScale

