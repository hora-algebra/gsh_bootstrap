module

public import GSH.Mixed.SiteProbe
public import GSH.Mixed.Geom.FiniteSchedule

@[expose] public section

/-!
The cost at a step tests a future live site, including at
that step. It never asks where the next site is if too far
away to be charged. The exclusive stop is part of the guard.
-/
set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Avoider GSH.Recall
open scoped Classical
noncomputable section

variable {α M V D : Type} {d L : Nat} {g : RawScale} {s : GSH.Sites.Scale}
variable {T : Action α M V} {R : Raw α g}

def Alive (P : Line) (i : Nat) := i<P.bound ∧ P.site i

theorem charged (P : Line) (δ i : Nat) :
    P.tick δ i=1 ↔ ∃ n, n≤40*δ ∧ Alive P (i+n) := by
  constructor
  · intro h
    unfold Line.tick at h
    split at h
    next c =>
      obtain ⟨live,hi⟩ := c
      have yes : P.site (P.pick i) := (search _ _ _).yes live
      have lo : min i P.bound ≤ P.pick i := (search _ _ _).lower
      refine ⟨P.pick i-i,by omega,?_⟩
      rw [show i+(P.pick i-i)=P.pick i by omega]
      exact ⟨live,yes⟩
    next => contradiction
  · rintro ⟨n,h,k,p⟩
    exact P.tick_one δ (by omega) k p (by omega)

namespace Probe

variable (T R) (w : Wide s g.d L)
variable (ha : Listed α) (hm : Listed M) (hd : Listed D)
variable (C : Code α M) (stop : Tape α M D g.d → Nat)
    (ruler : Tape α M D g.d → Ruler s)
variable (limit : Probe (fun t i => i<stop t))

include ha hm hd w limit

theorem live :
    Probe (fun t i => Tape.WellFormed L t ∧
      Alive (Tape.timeline T R s C t (stop t) (ruler t)).line i) := by
  apply (limit.two (site T R w ha hm hd C stop ruler) And).iff
  intro t i
  exact and_left_comm

omit ha hm hd w limit in
theorem tick {P : Tape α M D d → Line} {good : Tape α M D d → Prop}
    (active : Probe (fun t i => good t ∧ Alive (P t) i)) (δ : Nat) :
    Probe (fun t i => good t ∧ (P t).tick δ i=1) := by
  have h := somewhere (p:=fun t i n => good t ∧ Alive (P t) (i+n))
    (40*δ) (fun n _ => active.add n)
  apply h.iff
  intro t i
  rw [charged]
  constructor
  · rintro ⟨n,b,a,l⟩
    exact ⟨a,n,b,l⟩
  · rintro ⟨a,n,b,l⟩
    exact ⟨n,b,a,l⟩

end Probe
end
end GSH.Mixed.Cold
