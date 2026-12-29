module

public import GSH.PortProbe.Survey
public import GSH.Mixed.Surplus

@[expose] public section

/-! The current short answer is checked universally, on every valid
completion on which no new payment has just begun. -/
set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Geom.Tape Avoider GSH.Recall GSH.Incidence GSH.Mixed.PacketSpec
open scoped Classical
noncomputable section
variable {A M V Aux : Type} {g : RawScale} {R : Raw A g}
    {C : Code A M} {s : GSH.Sites.Scale} {L n b : Nat}
    {p : Param} {U : GSH.Beacon.Tables p} {D : GSH.Beacon.Ports U n}
    {T : Action A M V}
    {F : Almanac T R s C L (Record D M V b Aux)}
    {J : Dispatching F} {E : Ledger F}
    {a c z : PortRef A M V D b Aux g.d}
    {t t' x y v u : Incidence.Program A M V D b Aux g.d}
    {w : Journal A M (Record D M V b Aux) g.d}
    {i j k l m r q : Nat}
    {d : Bid p M V} {o : Ticket p M V}

open Journal Hot

open GSH.Bidding
variable {S S₁ : RegisterState A M V D b Aux g.d}
    {A₀ A₁ : Solicits p} {δ δ' : Int}
    {h : Replacement p} {m₀ : Mandate p M V}
    {B : GSH.Orbit.Lamp A} {Z : D.E.Coarse B.k}
    {W : Lens} {y₀ q₀ r₀ : Int} {brief : Option Int}
    {cut : Nat} {t₀ : Int}


namespace PortLift
open Dossier PortProbe Bulletin PortPack
variable {cap : AuditCap A M (Record D M V b Aux) g.d}
    {Y : Type} {ω : Incidence.Opening D V}
    {phi : AnswerKey p M V cap → Incidence.Program A M V D b Aux g.d →
      Incidence.Program A M V D b Aux g.d → Y}
    {get : Y → Header p M V (Survey D V)}
    {read : ((J.press E cap phi).agenda.queries L).Reader}


def Awake (read : ((J.press E cap phi).agenda.queries L).Reader)
    (state : read.C.Prefix) (y : Incidence.Program A M V D b Aux g.d) :=
  y≠[] ∧ (read.pending state y).1 ∧
    ∃ r, (read.pending state y).2=some r ∧ r.fresh=none

def ProtectedBy (read : ((J.press E cap phi).agenda.queries L).Reader)
    (get : Y → Header p M V (Survey D V))
    (state : read.C.Prefix) (ω : Incidence.Opening D V) :=
  ∀ y, Awake read state y →
    ∀ v, answer read get state y=some v → v.2.2 v.1.past ω

theorem up (read : ((J.press E cap phi).agenda.queries L).Reader)
    (cover : Covered J E cap)
    (wait : Waiting J E u y S x) (left : x≠[]) (right : y≠[]) :
    Awake read (read.C.act u) y := by
  have h := (wait.quiet.down (Nat.le_succ _)).judged cover wait.arrived.one
    (wait.arrived.opens (phi:=phi) cover) left
  rw [Awake,read.pending_act]
  refine ⟨right,wait.segment,_,?_,(wait.quiet.stable (phi:=phi) cover wait.arrived.one).endHere left⟩
  rw [←wait.place]
  exact h.1

theorem used {X Q Y : Type} {D : Round X Q Y V} {u y : List X}
    {r : Stroke Q Y V} (a : D.answer u y=some r) (g : r.fresh=none) :
    (D.scan u y).used≠[] := by
  induction u using Round.snoc generalizing y with
  | nil => cases a
  | append_singleton x f _ =>
    rw [Round.answer,Round.scan_one,Round.tick] at a
    dsimp only at a
    split at a
    · obtain rfl := Option.some.inj a
      rw [Round.scan_one,Round.tick]
      dsimp only
      simp [g]
    obtain rfl := Option.some.inj a
    grind

theorem Awake.valid (h : Awake read (read.C.act u) y) :
    Segment L (u++y) ∧ seals u=0 := by
  rw [Awake,read.pending_act] at h
  have ok : Segment L (u++y) := h.2.1
  exact ⟨ok,Classical.byContradiction fun e => ok.2 ⟨_,_,rfl,e,h.1⟩⟩

theorem Awake.left (h : Awake read (read.C.act u) y) (cover : Covered J E cap)
    (wait : Waiting J E u y S x) : x≠[] := by
  rw [Awake,read.pending_act] at h
  obtain ⟨_,_,r,a,g⟩ := h
  rw [←(wait.scan (phi:=phi) cover).2]
  exact used (D:=(J.press E cap phi).agenda.round) a g

end PortLift
end
end GSH.Mixed.Cold

