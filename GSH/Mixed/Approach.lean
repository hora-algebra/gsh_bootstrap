module

public import GSH.Mixed.Hard

@[expose] public section

/-!
From a physical reading to its ordered position. There may be no
eligible arrival in the gap, or possible general shortenings of
the step after a physical high. The latter possibility occurs,
for example, with a prospective single V.
-/
set_option autoImplicit false
namespace GSH.Pay.Board.Profile
open GSH.Control GSH.Forecast
open scoped Classical
noncomputable section

variable {I K S X : Type} {D : Board I K S}
  {L : Limits} {A : Tape K} {i j : I} {a : Answer K S}
  {s t u : Nat} (p : D.Profile X)

/-- Survivor query at a time s (after the payment on arrival).
The reference windows are as in §22.4. -/
def Red (s : Nat) (j : I) : Prop :=
  D.E.beginAt j < s ∧ D.E.general j ∧
    D.E.start j+p.scale.K ≤ D.E.block s+p.scale.a+2 ∧
    p.ref j ≤ D.E.block s+p.scale.a ∧ D.E.block s ≤ p.ref j+p.scale.c+2 ∧
    D.E.Survives j (D.E.block s-p.scale.lag)

structure Gap (s t : Nat) : Prop where
  clear : ∀ j, ¬p.Red s j
  inView : ∀ j, j ∈ D.keys → D.valid j → s < D.E.hits j → D.E.hits j ≤ t →
    D.E.general j ∧ D.E.hit j ≤ D.E.block s+p.scale.a

variable {p}

theorem Gap.blocked (g : p.Gap s t) (r : D.Ready L A j a)
    (lo : s < D.E.hits j) (hi : D.E.hits j ≤ t) : False := by
  obtain ⟨gen,bound⟩ := g.inView j r.member r.valid lo hi
  obtain ⟨nonterm,reserve,minB,maxB⟩ := p.accurate _ r.member r.valid gen
  have slack := p.scale.slack
  have start : D.E.block s ≤ D.E.hit j := D.E.monotone (Nat.le_of_lt lo)
  have before : D.E.beginAt j < s := by
    by_cases le : s ≤ D.E.beginAt j
    · have : D.E.block s ≤ D.E.start j := D.E.monotone le
      omega
    · omega
  apply g.clear j
  refine ⟨before,gen,by omega,by omega,by omega,?_⟩
  let B : Book I := ⟨fun _ => D.E,fun _ => 0,fun _ => p.ref,p.scale⟩
  exact B.survival_at (e:=0) r.tests nonterm
    (show D.E.block s-p.scale.lag ≤ D.E.hit j by omega)

theorem Gap.quiet (g : p.Gap s t) (prior : D.Quiet L A s) : D.Quiet L A t := by
  intro n le
  by_cases done : n ≤ s
  · exact prior _ done
  cases h : first L A (D.focus n).queue with
  | none => rfl
  | some pair =>
    obtain ⟨j,a⟩ := pair
    obtain ⟨⟨member,valid,time⟩,tests,run⟩ := D.local_iff.mp h
    exact False.elim (g.blocked (L:=L) (A:=A) (j:=j) (a:=a)
      ⟨member,valid,tests,run⟩ (by omega) (by omega))

variable (p) in
inductive Approach (s t : Nat) : Prop
  | literal (void : ∀ j, j ∈ D.keys → D.valid j → s < D.E.hits j →
      D.E.hits j ≤ t → False)
  | guarded (safe : p.Gap s t)

theorem Approach.arrive (h : p.Approach s t) (prior : D.Quiet L A s) :
    D.Quiet L A t := by
  cases h with
  | literal void => exact prior.extend void
  | guarded safe => exact safe.quiet prior
end
end GSH.Pay.Board.Profile
