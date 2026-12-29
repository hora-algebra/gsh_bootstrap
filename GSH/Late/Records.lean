module

public import GSH.Late.Segments
public import GSH.High.Late
public import GSH.Stages.Finite

@[expose] public section

/-!
The last slot in the finite record is for a product ending at the
cut, in case the last representative was a backward marker. No
comparison of monoid elements or cancellation is required.
-/
set_option autoImplicit false
namespace GSH.Late
open GSH.High GSH.Scan GSH.Avoider
open GSH.Mix.Keys GSH.Mix.Period GSH.Mix.Runs GSH.Mix.Products

variable {A M V : Type} {n k i : Nat} {τ x y t l r : Int}
    {F : Frame n τ k} {Z : Markers A F} {f u : Line A} {w : Path}
    {j : Family n} (T : Action A M V)

abbrev Data (n : Nat) (M : Type) := Fin (n+1) → M × Bool

theorem listed (e : Listed M) (n : Nat) : Listed (Data n M) :=
  Stages.listed_pi (Listed.fin _) (fun _ => e.prod ⟨[false,true],fun a => by cases a <;> simp⟩)

def point (n : Nat) (w : Path) (x : Int) (i : Nat) :=
  if i≤n then min (w i).rep x else x

def record (j : Family n) (f : Line A) (w : Path) (x : Int) : Data n M := fun i =>
  (block T f (point n w x i.val) (point n w x (i.val+1)),
    if i.val≤j.h.val+1 then (w i.val).bit else false)

def sleeve (F : Frame n τ k) (j : Family n) (c : Word A) (f : Line A) (x : Int) :=
  ∃ u, Periodic c.length u ∧ cut u 0 c.length=c ∧
    Aligned f u x 0 0 (F.lev (j.h.val+1)).G

def passed (F : Frame n τ k) (Z : Markers A F) (j : Family n) (c : Word A)
    (d : Data n M) (h : Word A) :=
  ∀ f x t w, F.band j x → Track Z f t w → cut f 0 x=h → sleeve F j c f x →
    x≤(w (j.h.val+1)).raw ∧ record T j f w x=d

theorem prefix_bit {g : Line A} {b : Path}
    (data : record T j f w x=record T j g b y) (lo : i≤j.h.val+1) :
    (w i).bit=(b i).bit := by
  have ne := congrArg Prod.snd (congrFun data ⟨i,by omega⟩)
  simpa only [record,ite_eq_left lo] using ne

theorem prefix_edge {g : Line A} {b : Path}
    (data : record T j f w x=record T j g b y) (hi : i<n) :
    block T f (min (w i).rep x) (min (w (i+1)).rep x)=
      block T g (min (b i).rep y) (min (b (i+1)).rep y) := by
  have ne := congrArg Prod.fst (congrFun data ⟨i,by omega⟩)
  simpa only [record,point,ite_eq_left (show i≤n by omega),ite_eq_left (show i+1≤n by omega)] using ne

theorem prefix_last {g : Line A} {b : Path}
    (data : record T j f w x=record T j g b y) :
    block T f (min (w n).rep x) x=block T g (min (b n).rep y) y := by
  have ne := congrArg Prod.fst (congrFun data ⟨n,by omega⟩)
  simpa [record,point,show ¬n+1≤n by omega] using ne

theorem margin (on : F.band j x) (late : j.late=true) :
    let q := F.lev (j.h.val+1)
    (F.lev j.h.val).M<q.G ∧ q.C+(F.lev j.h.val).M<q.G ∧
    τ*q.d<q.G ∧ q.G>0 ∧ 100*q.G<x ∧ x<q.W ∧
    61*q.d<q.G ∧ q.W+2*q.G<q.M ∧ q.W+2*q.G<q.B ∧ 3*(q.W+2*q.G)<q.B := by
  simp only [Frame.band,late,↓reduceIte] at on
  rcases F.strong j.h.isLt with ⟨⟨_,_,_,_,_,_⟩,_,_,_,_,_,_,_,_,_,_,_,_⟩
  dsimp only
  omega

theorem initial (run : Track Z f t w) (hi : i≤j.h.val) :
    (w i).rep≤(F.lev j.h.val).M := by
  have := run.bounds i (by omega)
  have := F.grow hi (by omega)
  omega

theorem later (run : Track Z f t w) (lo : j.h.val+1<i) (hi : i≤n) :
    (F.lev (j.h.val+1)).M<(w i).rep := by
  cases i with
  | zero => omega
  | succ i =>
    have := F.grow (show j.h.val+1≤i by omega) (by omega)
    have := run.step_bounds (i:=i) (by omega)
    change (F.lev (j.h.val+1)).M<(w (i+1)).rep
    omega

end GSH.Late
