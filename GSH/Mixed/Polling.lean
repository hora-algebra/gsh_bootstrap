module

public import GSH.Mixed.RunNow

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
  {a c z : PortRef α M V D₀ b Aux g.d}
  {i j k q r m : Nat}

open Journal Hot
variable {t t' x y : Incidence.Program α M V D₀ b Aux g.d}

variable {J : Dispatching F} {E : Ledger F} {A : AuditCap α M (Record D₀ M V b Aux) g.d}
    {u : Start p M V} {o : Ticket p M V} {d₀ : Bid p M V}
variable {B : Stored p M V} {r₀ : Claim p M V A}
    {X : Type} {phi : AnswerKey p M V A → Incidence.Program α M V D₀ b Aux g.d →
      Incidence.Program α M V D₀ b Aux g.d → X}

variable {S S₁ S₂ : RegisterState α M V D₀ b Aux g.d} {z₀ : Mandate p M V}

namespace Dossier


variable (S)
def sample (J : Dispatching F) (E : Ledger F)
    (t : Incidence.Program α M V D₀ b Aux g.d) :=
  J.record E (Capsule.still _) S.past S.start t

def poll (J : Dispatching F) (E : Ledger F)
    (t : Incidence.Program α M V D₀ b Aux g.d) :=
  (S.sample J E t).episode E.times U

variable {S}
theorem independent (i : Nat) :
    let r := (J.record E A S.past S.start t).request i
    let v := (S.sample J E t).request i
    r.pos=v.pos ∧ r.terminal=v.terminal ∧ r.general=v.general := by
  by_cases k : ∃ o : Nat × Bid p M V, J.applyFor E S.past S.start t i o.1 o.2
  · obtain ⟨⟨j,d⟩,k⟩ := k
    dsimp only [sample]
    rw [Dispatching.charge k,Dispatching.charge k]
    exact ⟨rfl,rfl,rfl⟩
  dsimp only [sample,Dispatching.record,Ledger.book]
  rw [Shots.request,dite_eq_right k,Shots.request,dite_eq_right k]
  exact ⟨rfl,rfl,rfl⟩

theorem poll_eq :
    (J.record E A S.past S.start t).episode E.times U=S.poll J E t := by
  unfold poll Booklet.episode
  congr 1
  · exact funext fun i => congrArg applyAt (independent (J:=J) (E:=E) (A:=A) (S:=S) (t:=t) i).1
  · exact funext fun i => (independent (J:=J) (E:=E) (A:=A) (S:=S) (t:=t) i).2.2
  exact funext fun i => (independent (J:=J) (E:=E) (A:=A) (S:=S) (t:=t) i).2.1

structure Granted (S : RegisterState α M V D₀ b Aux g.d)
    (J : Dispatching F) (E : Ledger F)
    (t : Incidence.Program α M V D₀ b Aux g.d) (i j : Nat) (d₀ : Bid p M V) : Prop where
  applied : J.applyFor E S.past S.start t i j d₀
  signal : ((S.sample J E t).notice i).present
  checks : (S.poll J E t).Wins i
  waited : Shots.ready F S.past (E.times.near+E.times.delay) t i j d₀
  allowed : S.admitted F t j d₀.plan

namespace Granted
variable (h : S.Granted J E t i j d₀)
include h

theorem confirms (single : One t) (A : AuditCap α M (Record D₀ M V b Aux) g.d) :
    J.Success E A S.past S.start S.cache t i j (S.outcome A F t j d₀.plan) :=
  Dispatching.endorsed single h.applied ⟨h.signal,by rw [poll_eq];exact h.checks⟩ h.waited
    (applies h.allowed)

theorem hits : (S.poll J E t).hits i=applyAt j :=
  congrArg applyAt (congrArg Request.pos (Dispatching.charge (A:=Capsule.still _) h.applied))

theorem hit : (S.poll J E t).hit i=E.beat S.past t j := by
  unfold Control.Episode.hit
  rw [h.hits]
  exact ((S.sample J E t).application_block E.times U j).trans
    (by change E.beat S.past t (j+1-1)=_;rw [Nat.add_sub_cancel])

theorem general : (S.poll J E t).general i=d₀.plan.aim.general :=
  congrArg Request.general (Dispatching.charge (A:=Capsule.still _) h.applied)

theorem terminal : (S.poll J E t).terminal i=decide (d₀.plan.mode=Pay.Mode.terminalV) :=
  congrArg Request.terminal (Dispatching.charge (A:=Capsule.still _) h.applied)

theorem positive : 0<j ∧ j≤t.length := by
  refine ⟨?_,h.applied.bounds.2⟩
  by_cases eq : j=0
  · have a := h.applied
    obtain ⟨k,o,_,u,rfl⟩ := a
    subst j
    rcases u.2.2.2 with l|r
    · exact (Nat.not_le_of_gt l.2.2.1
        (point_order _ _ (Nat.zero_le _))).elim
    have e : t=[] := List.eq_nil_of_length_eq_zero r.1.symm
    have z := r.2.1.count
    rw [e] at z
    contradiction
  omega

theorem present : i≤j :=
  (before_apply.mp (by
    have l := Nat.lt_of_le_of_lt ((S.poll J E t).ordered i) h.checks.active
    rw [h.hits] at l
    exact l))

theorem ordinary (o : d₀.plan.mode≠Pay.Mode.terminalV) :
    FirstGap t j ∧ S.first<S.position t j ∧ Alive (F.changed (S.script t)) (S.position t j) := by
  obtain ⟨k,y,_,u,rfl⟩ := h.applied
  have m := u.ord o
  exact ⟨m.1,Nat.lt_of_le_of_lt (bounds _ _ _).1 m.2.2.1,m.2.2.site⟩

theorem valid : Almanac.permitted L (S.script t) := h.applied.perm

theorem end_eq (o : d₀.plan.mode=Pay.Mode.terminalV) : j=t.length ∧ Through t := by
  obtain ⟨k,y,_,u,rfl⟩ := h.applied
  exact ⟨(u.term o).1,(u.term o).2.1⟩

end Granted

theorem born (w : J.Success E A S.past S.start S.cache t i j r₀) :
    ∃ d, S.Granted J E t i j d ∧ r₀=S.outcome A F t j d.plan := by
  obtain ⟨d,k,v,e⟩ := Dispatching.Success.approved w
  obtain ⟨c,l⟩ := obtained (S:=S) e
  have q := w.wins
  rw [poll_eq] at q
  exact ⟨d,⟨k,w.1,q,v,c⟩,l⟩

theorem marked (cover : Covered J E A) (one : One t) :
    (J.press E A phi).agenda.focus (S.written A) t j=some (i,r₀) ↔
      ∃ d, S.Granted J E t i j d ∧ r₀=S.outcome A F t j d.plan := by
  rw [written,cover.marked]
  constructor
  · exact born
  rintro ⟨d,k,rfl⟩
  exact k.confirms one A

end Dossier
end
end GSH.Mixed.Cold

