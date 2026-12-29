module

public import GSH.GuardScale.Window

@[expose] public section

/-!
Transfer from the common physical scalar to the guards used by
the actual terminal and the earlier veto. The fixed tolerances
allow a full step of either fine orientation.
-/
set_option autoImplicit false
namespace GSH.GuardScale
noncomputable section
open Classical GuardBook
variable {F Q x y z a b n d t v m k α β : Int}
open Pack
variable {A P R : Type} {w : Schema A P R} {j : Stages.Part}
    {N : Int}

namespace Window
variable (W : Window w j N) {l r : Cell j A P R}


theorem trueSum (u : W.element x l) (v : W.element y r)
    (near : Near N (x+y) z (300*W.stride)) :
    TrueSum w.toScale (W.digits z) l r :=
  fun i => (W.stable u v near i).mono (by have := w.width;omega)

theorem terminal (u : W.element x l) (v : W.element y r)
    (near : Near N (x+y) (z+d) (300*W.stride)) :
    TrueSum w.toScale (valSum (W.digits z) (W.digits d)) l r := by
  have q := W.stable (W.genuine z) (W.genuine d)
    ((Mix.Carry.Close.refl (z+d) N).mono (s:=300*W.stride) (by have := W.pos;omega))
  have t := W.stable u v near
  exact fun i => ((q i).symm.trans (t i)).mono (by have := w.width;omega)

theorem earlier (u : W.element x l) (v : W.element y r)
    (near : Near N (x+y) z (300*W.stride))
    (change : Near N d a (300*W.stride)) :
    Earlier w.toScale (W.digits z) (W.digits d) (W.digits a) l r := by
  refine ⟨W.trueSum u v near,?_⟩
  have z₀ : ∀ i, W.digits 0 i=0 := by
    have q : W.value 0=0 := by unfold value;rw [Int.zero_ediv,Int.zero_emod]
    have e : W.block.dec 0=W.block.side false :=
      (W.block.edge (W.block.reading 0) false).mp (by
        exact W.block.calculate (show Digit W.order 0 from q ▸ W.legal 0))
    intro i
    rw [digits,q,e]
    rfl
  have t := W.stable (W.genuine d) (W.genuine 0)
    (z:=a) (by rw [Int.add_zero];exact change)
  intro i
  have h := t i
  rw [z₀,Int.add_zero] at h
  exact h.mono (by have := w.width;omega)

end Window
end
end GSH.GuardScale

