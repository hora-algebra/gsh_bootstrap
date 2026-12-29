module

public import GSH.Mixed.Prospective

@[expose] public section

/-!
The amount of old cache that a new free launch would inspect
is zero. A fresh V only needs ages younger than its own post.
A fresh H has at least d visits before a possible orbit target.
-/
set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Geom.Tape Avoider GSH.Recall
open scoped Classical
noncomputable section
variable {α β M D V : Type} {d L : Nat} {g : RawScale} {s : GSH.Sites.Scale}

open GSH.Incidence GSH.Mixed.PacketSpec
variable {p : Param} {U : GSH.Beacon.Tables p} {n b : Nat}
  {D₀ : GSH.Beacon.Ports U n} {Aux : Type}
  {T : Action α M V} {R : Raw α g} {C : Code α M}
  {F : Almanac T R s C L (Record D₀ M V b Aux)}
  {w v : Journal α M (Record D₀ M V b Aux) g.d}
  {i j k q r m : Nat}

open Journal Hot
variable {t t' x y : Incidence.Program α M V D₀ b Aux g.d}

variable {J : Dispatching F} {E : Ledger F} {A : AuditCap α M (Record D₀ M V b Aux) g.d}
    {u : Start p M V} {d₀ : Bid p M V}
variable {B : Stored p M V} {r₀ : Claim p M V A}
    {X : Type} {phi : AnswerKey p M V A → Incidence.Program α M V D₀ b Aux g.d →
      Incidence.Program α M V D₀ b Aux g.d → X}

variable {S S₁ S₂ : RegisterState α M V D₀ b Aux g.d} {z₀ : Mandate p M V}

namespace Dossier

variable {a c z : PortRef α M V D₀ b Aux g.d}
    {o : Ticket p M V} {d₁ : Bid p M V}

def Limited (m : Mandate p M V) :=
  ∀ k, 0<k → m.aim.target=.orbit k → m.mode.width p.L≤k

theorem high_limited {y : HName p} {act : HAction p M V} (h : y.fresh) :
    Limited (.high act y.goal) := by
  intro k _ e
  change y.goal=.orbit k at e
  rw [e]
  rw [HName.goal] at e
  have len := p.L.veryLong
  unfold HName.fresh at h
  split at e
  · cases e
    exact Nat.le_trans (Nat.min_le_left p.L.d _) (by omega)
  contradiction

theorem low_limited (u : LowPlan p M V) (g : Pay.Goal) :
    Limited (.low u 0 g) := by
  intro k l e
  change g=.orbit k at e
  subst g
  simp only [Mandate.mode,Pay.Mode.width]
  omega

theorem limited (u : J.all w i j=some o) : Limited o.plan := by
  rw [Dispatching.all] at u
  split at u
  · obtain ⟨_,_,_,_,x⟩ := Almanac.h_valid.mp u
    rw [highResult] at x
    split at x
    · next f => cases x;exact high_limited f
    contradiction
  obtain ⟨a,c,e,rfl⟩ := Dispatching.low_valid u
  rw [J.low_own e] at u
  split at u
  · contradiction
  split at u

  · simp only [Almanac.askV,billV] at u
    split at u
    · cases u;exact low_limited _ _
    contradiction
  rw [Almanac.askU] at u
  split at u
  · obtain ⟨z,_,m⟩ := Option.bind_eq_some_iff.mp u
    obtain ⟨h,_,e⟩ := Option.bind_eq_some_iff.mp m
    split at e
    · next f => cases e;exact high_limited f
    contradiction
  contradiction

theorem mode_bound (p : Param) (z : Pay.Mode) : z.width p.L≤p.L.d := by
  have := p.L.age
  have := p.L.window
  cases z <;> simp only [Pay.Mode.width] <;> omega

theorem Limited.fits (a : Limited z₀)
    (u : Attend (F.changed (S.script t)) (S.position t k))
    (m : z₀.aim.Moves (F.changed (S.script t)) s.δ (S.position t k) (S.position t j)) :
    z₀.mode.width p.L≤elapsed (F.changed (S.script t)) S.first (S.position t j) := by
  have f : S.first≤S.position t k := (bounds S.past t k).1
  have l := m.1
  have h := m.2.2.1
  cases e : z₀.aim.target with
  | orbit n =>
    rw [e] at h
    have z : 0<n := by
      cases n with
      | zero => exact (Nat.ne_of_lt l h.2.2).elim
      | succ => exact Nat.succ_pos _
    obtain ⟨_,_,r⟩ := u
    have eq : block (F.changed (S.script t)) (S.position t j)=
        block (F.changed (S.script t)) (S.position t k)+n :=
      (F.changed _).proceed r h.2.2 h.1

    have old : block (F.changed (S.script t)) S.first≤
        block (F.changed (S.script t)) (S.position t k) := (F.changed _).label_mono f
    exact Nat.le_trans (a n z e) (by unfold elapsed;omega)
  | general n k =>
    have g : z₀.aim.general := by rw [Aim.general,e]
    rw [general_width z₀ g]
    exact elapsed_pos (Nat.lt_of_le_of_lt f l)
  | terminal => exact (m.open e).elim

theorem Eligible.fits (h : S.Eligible J E t i j d₀) :
    d₀.plan.mode.width p.L≤S.span F t j := by
  rw [span,capElapsed,ite_eq_left (show Almanac.permitted L (S.script t) from h.1.perm)]
  refine Nat.le_min.mpr ⟨mode_bound _ _,?_⟩
  obtain ⟨_,_,k,o,_,e,r,rfl⟩ := eligible.mp h
  rcases r.2.2.2 with a|a
  · exact (limited e).fits (S:=S) (t:=t) (k:=k) (j:=j) a.2.1 a.2.2
  have end₀ := (Mandate.terminal r.2.1).mpr a.2.2.1
  change o.plan.mode.width p.L≤_
  rw [end₀,Pay.Mode.width]
  exact Nat.zero_le _


end Dossier
end
end GSH.Mixed.Cold

