module

public import GSH.Mixed.PlanTime

@[expose] public section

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

open GSH.Control
variable {Θ η : Nat}


def Hazard (S : RegisterState α M V D₀ b Aux g.d) (J : Dispatching F)
    (E : Ledger F) (t : Incidence.Program α M V D₀ b Aux g.d)
    (Θ η b i : Nat) :=
  (S.poll J E t).Survives i (b-η) ∧
    ∃ k o n r, (J.pages E S.past S.start).draw t i k=some o ∧
      o.plan.aim.target=.general n r ∧
      E.beat S.past t k+n≤b+Θ ∧ b≤E.beat S.past t k+n+400

theorem poll_start : (S.poll J E t).start i=E.beat S.past t (i-1) :=
  (S.sample J E t).start E.times U i

theorem Hazard.early (h : S.Hazard J E t Θ η q i) (a : Arrived J E S t)
    (k : Reserves J) : (S.poll J E t).start i+p.L.k≤q+Θ := by
  obtain ⟨_,n,o,r,z,w,l,m,_⟩ := h
  rw [poll_start]
  exact Nat.le_trans
    (Nat.add_le_add (E.steady _ _ ((J.pages _ _ _).order w)) (a.order k w r z l)) m

theorem survival {I : Type} {D : Episode I} {a : I} (pay : D.Wins a)
    (ord : D.terminal a=false) (early : i≤D.hit a) : D.Survives a i := by
  refine ⟨pay.toAllowed,ord,?_⟩
  intro j completed guessed far

  have before : D.beginAt j < D.hits a := by
    by_cases h : D.beginAt j < D.hits a
    · exact h
    have late : D.hit a≤D.start j := D.monotone (Nat.le_of_not_gt h)
    omega
  apply pay.tests j completed before far
  rintro ⟨_,term|⟨_,eq⟩⟩
  · rw [ord] at term; contradiction
  · omega

theorem Granted.hazard (h : S.Granted J E t i j d₀)
    (gen : d₀.plan.aim.general) (order : q-η≤E.beat S.past t j)
    (near : E.beat S.past t j≤q+Θ) (prev : q≤E.beat S.past t j) :
    S.Hazard J E t Θ η q i := by
  obtain ⟨k,o,n,r,a,c,b,m⟩ := h.plan_time gen
  refine ⟨survival h.checks ?_ (h.hit ▸ order),k,o,n,r,a,c,by omega,by omega⟩
  rw [h.terminal,decide_eq_false (h.real_target gen)]

theorem Hazard.tight (a : Arrived J E S t) (k : Reserves J)
    (h : S.Hazard J E t Θ η q i) (g : S.Hazard J E t Θ η r j)
    (e : q+Θ+η<r+p.L.k) (f : r+Θ+η<q+p.L.k) :
    q≤r+Θ+400 := by
  have z := h.early a k
  have w := g.early a k
  obtain rfl := (S.poll J E t).one_survivor h.1 g.1 (by omega) (by omega)

  obtain ⟨_,m,n,x,y,u,o,_,v⟩ := h
  obtain ⟨_,m',n',x',y',u',o',w',_⟩ := g
  obtain rfl := (J.pages E S.past S.start).unique u u'
  rw [u] at u'
  obtain rfl := Option.some.inj u'
  rw [o] at o'
  cases o'
  omega

theorem Quiet.pending (a : S.Quiet J E t i)
    (safe : ∀ k, ¬S.Hazard J E t Θ η ((S.poll J E t).start i) k) :
    S.Pending J E t i := by
  refine ⟨a,?_⟩
  intro _ k l d g _ gen e
  exact safe _ (g.hazard gen (by omega) (by omega) (by omega))

end Dossier
end
end GSH.Mixed.Cold

