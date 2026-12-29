module

public import GSH.Mixed.Verified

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

theorem FirstGap.clear {t : Tape α M D d} (gap : FirstGap t i)
    (segment : One t) : seals (t.take i)=0 := by
  apply Classical.byContradiction
  intro h
  have o := (List.take_append_drop i t).symm
  rcases gap.2 with a|⟨u,a,z⟩
  · rw [a] at h;exact h rfl
  rw [z, List.append_assoc] at o
  apply segment
  refine ⟨_,_,o,?_,by simp⟩
  rw [z,seals_append,show seals ([Symbol.letter a] : Tape α M D d)=0 from rfl,
    Nat.add_zero] at h
  exact h

theorem Mandate.immutable (A : AuditCap α M (Record D₀ M V b Aux) g.d)
    (d₀ : Mandate p M V) :
    Register.Immutable Content.target (d₀.notify F w A t i) :=
  fun _ _ _ e => (Register.writes _ _ e).1

namespace Dispatching
abbrev OpeningTests (J : Dispatching F) (E : Ledger F)
    (A : AuditCap α M (Record D₀ M V b Aux) g.d)
    (w : Journal α M (Record D₀ M V b Aux) g.d) (u : Start p M V)
    (t : Incidence.Program α M V D₀ b Aux g.d) (i : Nat) :=
  let r := J.record E A w u t
  (r.notice i).present ∧ (r.episode E.times U).Wins i

namespace Success
variable (e : J.Success E A w u B t i j r₀)
include e

theorem tests : J.OpeningTests E A w u t i := ⟨e.1,e.wins⟩

theorem approved :
    ∃ d, J.applyFor E w u t i j d ∧
      Shots.ready F w (E.times.near+E.times.delay) t i j d ∧
      (d.plan.notify F w A t j).run p.L (Register.reveal Content.target B)=some r₀ := by
  have g := e.at_now
  have b : ((J.pages E w u).request F w (F.writer w A)
      (E.times.near+E.times.delay) t i).valid := g.1.2.1
  obtain ⟨d,l,a⟩ := Shots.requested b
  have k : ((J.pages E w u).request F w (F.writer w A)
      (E.times.near+E.times.delay) t i).pos=j := g.2
  rw [k] at a l
  have m := e.act
  rw [Dispatching.charge l] at m
  exact ⟨_,l,a,m⟩

theorem effect (k : J.applyFor E w u t i j d₀) :
    (d₀.plan.notify F w A t j).run p.L (Register.reveal Content.target B)=some r₀ := by
  have a := e.act
  rw [Dispatching.charge k] at a
  exact a

end Success

theorem endorsed (s₀ : One t) (k : J.applyFor E w u t i j d₀)
    (h : J.OpeningTests E A w u t i)
    (v₀ : Shots.ready F w (E.times.near+E.times.delay) t i j d₀)
    (r₁ : (d₀.plan.notify F w A t j).run p.L (Register.reveal Content.target B)=some r₀) :
    J.Success E A w u B t i j r₀ := by
  have legal : ((J.record E A w u t).page E.times U).legal t i := by
    unfold Page.legal Page.ends Booklet.page Booklet.board
    dsimp only
    simp only [charge k]
    change 0<j ∧ j≤t.length ∧
      (if d₀.plan.mode=Pay.Mode.terminalV then j=t.length ∧ Through t else seals (t.take j)=0)
    obtain ⟨a,o,_,m,rfl⟩ := k
    change 0<j ∧ j≤t.length ∧
      (if o.plan.mode=Pay.Mode.terminalV then j=t.length ∧ Through t else seals (t.take j)=0)
    have last := m.within.2
    by_cases term : o.plan.mode=Pay.Mode.terminalV
    · obtain ⟨e,z,_⟩ := m.term term
      have pos : 0<t.length := by
        rcases z with ⟨_,_,_,_,rfl,_⟩;simp
      exact ⟨by omega,last,by rw [ite_eq_left term];exact ⟨e,z⟩⟩
    have g := m.ord term
    have y : 0<j := Nat.lt_of_not_ge fun bad =>
      Nat.not_le_of_gt g.2.2.1 (point_order _ _ (Nat.le_trans bad (Nat.zero_le _)))
    exact ⟨y,last,by rw [ite_eq_right term];exact g.1.clear s₀⟩
  refine ⟨h.1,?_,legal,?_,?_,h.2,?_⟩
  · rw [charge k];exact v₀
  · rw [charge k];exact Mandate.immutable _ _
  · rw [charge k];rfl
  rw [charge k]
  exact r₁

theorem permitted (s₀ : One t) (k : J.applyFor E w u t i j d₀)
    (h : J.OpeningTests E A w u t i)
    (v₀ : Shots.ready F w (E.times.near+E.times.delay) t i j d₀)
    (ready : let f := d₀.plan.notify F w A t j
      d₀.plan.mode.ready p.L f.span (f.incoming p.L (Register.reveal Content.target B))) :
    ∃ r, J.Success E A w u B t i j r := by
  have possible : let f := d₀.plan.notify F w A t j
      ∃ r, f.run p.L (Register.reveal Content.target B)=some r :=
    Pay.Receipt.regardless ready
  obtain ⟨r,x⟩ := possible
  exact ⟨r,endorsed s₀ k h v₀ x⟩

end Dispatching
end
end GSH.Mixed.Cold

