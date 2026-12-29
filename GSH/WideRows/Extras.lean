module

public import GSH.WideRows.Sweep

@[expose] public section

/-!
Reduction of the extra targets to an ordinary A sweep. The
varying guard may run over an entire band if its variations
preserve the period of the given canonical continuation.
-/
set_option autoImplicit false
namespace GSH.WideRows
open GSH.High GSH.Avoider GSH.Scan GSH.Mix.Period
variable {A M V : Type} {n k : Nat} {τ t D C q : Int}
    {s : Family n} {F : Frame n τ k} {Z : Markers A F}
    {T : Action A M V} {f : Line A} {u : Line A → Int → Prop}

def Extra (F : Frame n τ k) (u : Line A → Int → Prop) (f : Line A) (t : Int) :=
  ∀ v b, u v b → ∃ g, 0≤g ∧ g<F.a ∧ Same 0 (30*F.N) v (shift f g) ∧
    b%(F.lev n).L=(t-g)%(F.lev n).L

theorem synthetic (l : List (M × Bool)) (all : ∀ x, x∈l) (hp : Extra F u f t) :
    Small (limit l.length) (Pool T Z D u s) := by
  let j : Family n := ⟨s.h,false⟩
  let a := (F.lev (s.h.val+1)).T
  apply family (j:=j) (f:=shift f (-a)) (t:=t+a) l all (by simp [High.Pure,j])
  intro v b hb
  obtain ⟨g,lo,hi,same,eq⟩ := hp v b hb
  refine ⟨a+g,?_,?_,?_⟩
  · simp only [Frame.band,j,Bool.false_eq_true,↓reduceIte]
    unfold a;omega
  · intro i l r
    unfold shift
    rw [show -a+(a+g+i)=g+i by omega]
    exact same i l r
  rwa [show t+a-(a+g)=t-g by omega]

theorem single (fixed : ∀ v b, u v b →
    Same 0 (30*F.N) v f ∧ b%(F.lev n).L=t%(F.lev n).L) :
    Extra F u f t := by
  intro v b hb
  obtain ⟨x,y⟩ := fixed v b hb
  refine ⟨0,Int.le_refl 0,F.ap,?_,by simpa using y⟩
  intro i lo hi
  simpa only [shift,Int.zero_add] using x i lo hi

theorem periodic (per : Periodic q f) (steps : ∀ v b, u v b →
    Same 0 (30*F.N) v f ∧ ∃ g, 0≤g ∧ g<F.a ∧ q∣g-C ∧
     b%(F.lev n).L=(t-g)%(F.lev n).L) :
    Extra F u (shift f (-C)) t := by
  intro v b hb
  obtain ⟨txt,g,lo,hi,div,eq⟩ := steps v b hb
  refine ⟨g,lo,hi,?_,eq⟩
  intro i a z
  unfold shift
  rw [show -C+(g+i)=i+(g-C) by omega,per.more div]
  exact txt _ a z

end GSH.WideRows
