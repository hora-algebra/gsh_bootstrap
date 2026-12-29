module

public import GSH.Mixed.Neighborhood

@[expose] public section

/-!
The last-displacement rule is a marked observation. The bit
and the chosen center displacement can be read jointly. A
later passive delimiter is included in the truncation test.
-/
set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Avoider
open scoped Classical
noncomputable section
variable {α M D V : Type} {d : Nat}

def Exposed (p : Kind → Nat → Prop) (t : Tape α M D d) (n : Nat) :=
  ∃ k j y r, Tape.Finished t n k j y r ∧ k≠.passive ∧ p k (min j.val (Tape.delay r))

namespace Probe

theorem marked (k : Kind) (n : Fin (3*d+1)) (p : Nat → Prop) :
    Probe (fun t : Tape α M D d => fun b => ∃ y r,
      Tape.Finished t b k n y r ∧ p (min n.val (Tape.delay r))) := by
  let v (a : Symbol α M D d) := ∃ y, a=.output n k y
  apply (occurrence (p:=v) ((Observable.delay n.val).map p)).iff
  intro t b
  constructor
  · rintro ⟨u,_,r,e,c,⟨z,rfl⟩,h⟩
    exact ⟨z,r,⟨u,e,c⟩,h⟩
  · rintro ⟨z,r,⟨u,e,c⟩,h⟩
    exact ⟨u,_,r,e,c,⟨z,rfl⟩,h⟩

theorem exposed (p : Kind → Nat → Prop) :
    Probe (Exposed (α:=α) (M:=M) (D:=D) (d:=d) p) := by
  let e (t : Tape α M D d) (b : Nat) (k : Kind) (n : Fin (3*d+1)) :=
    ∃ y r, Tape.Finished t b k n y r ∧ k≠.passive ∧ p k (min n.val (Tape.delay r))
  have h : Probe e := by
    apply families Kind.listed
    intro k

    apply families (Listed.fin _)
    intro n
    exact marked k n (fun r => k≠.passive ∧ p k r)
  exact h.map (fun f => ∃ k j, f k j)

theorem active :
    Probe (fun t : Tape α M D d => fun n => Tape.Active t n) := by
  apply (exposed (fun _ _ => True)).iff
  simp [Exposed,Tape.Active]

variable (T : Action α M V) (a : α) (ha : Listed α) (hm : Listed M)
include ha hm

theorem bridge : Probe (Tape.bridge (D:=D) (d:=d) T a) := by
  have h := somewhere (α:=α) (M:=M) (D:=D) (d:=d)
    (p:=fun t n i => 0<i ∧ Clean (Tape.base T a t) (n-3*d) (n+(10*d+1)) i)
    d (fun i _ => ((base T a ha hm).clean _ _ i).map (fun b => 0<i ∧ b))
  apply (active.two h And).iff
  intro t n
  unfold Tape.bridge
  rw [Nat.add_assoc n]
  exact and_congr Iff.rfl (exists_congr (fun i => and_left_comm))

theorem signal : Probe (Tape.signal (D:=D) (d:=d) T a) :=
  (bridge T a ha hm).two (base T a ha hm) (fun b x => if b then (x.1,some T.unit) else x)

theorem observed {g : RawScale} (R : Raw α g) :
    Probe (Tape.observed (D:=D) T R) :=
  signal T R.letter ha hm

end Probe
end
end GSH.Mixed.Cold
