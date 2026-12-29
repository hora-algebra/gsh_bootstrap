module

public import GSH.Mixed.Disclosure
public import GSH.Mixed.EarlyBound

@[expose] public section

/-!
The actual hot agenda associated to a literal ledger. These
parameters do not contain any affine observer value from the
outside. The signatures of all raw ports are frozen before
the clock for the coded histories is selected.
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
  {a c z : PortRef α M V D₀ b Aux g.d}
  {i j k q r m : Nat}

open Journal Almanac Hot
variable {K Y J : Type} {E : Ledger F}


structure Edition (E : Ledger F) (K Y J : Type) where
  target : K → Pay.Goal
  start : Y
  prior : Y → Journal α M (Record D₀ M V b Aux) g.d
  held : Y → Message.Old p
  shots : Y → Shots (Symbol α M (Record D₀ M V b Aux) g.d) p M V
  author : Y → Author (Symbol α M (Record D₀ M V b Aux) g.d) p M V K Y
  balance : Y → Incidence.Program α M V D₀ b Aux g.d → V
  fields : Hot.Entry p.L K Y → Incidence.Program α M V D₀ b Aux g.d →
    Incidence.Program α M V D₀ b Aux g.d → J

namespace Edition
variable (W : Edition E K Y J)
    {u t x y : Incidence.Program α M V D₀ b Aux g.d}

def delay (_ : Edition E K Y J) := E.times.near + E.times.delay

def send (b : Y) := (W.shots b).request F (W.prior b) (W.author b) W.delay

def agenda : Agenda T p (Record D₀ M V b Aux) K Y J g.d where
  times := E.times
  table := U
  target := W.target
  initial := W.start
  build b t := E.book (W.prior b) t (W.held b) (W.send b t) (W.balance b t)
  query := W.fields

def fits (l : Y) (u : Incidence.Program α M V D₀ b Aux g.d) :=
  ∀ x, permitted L (attach (W.prior l) x) ↔ WellFormed L (u++x)

structure Sound : Prop where
  final : F.Final
  origin : W.fits W.start []
  next : ∀ b t i v owner,
    W.fits (((W.author b).decide t i v).command.give owner)
      (Journal.erase (W.prior b) ++ t.take i)
  causal : ∀ b, (W.shots b).Causal F (W.prior b) W.delay
  stable : ∀ b, (W.author b).Fixed F (W.prior b)
  settles : ∀ b, Observable (W.balance b)
  values : ∀ b, Bilateral (W.fields b)

theorem cold (h : W.Sound) : W.agenda.Finite :=
  observableAgenda _ h.values (fun b => E.available _ _
    ((W.shots b).issue F _ _ _) (h.settles b))

abbrev launch (l : Y) (t : Incidence.Program α M V D₀ b Aux g.d) (i j : Nat) :=
  (W.shots l).Submitted F (W.prior l) t i j

abbrev pointAt (l : Y) (t : Incidence.Program α M V D₀ b Aux g.d) (i j : Nat) :=
  (W.agenda.poll l t).atPoint E.times U i j

abbrev tag (l : Y) (t : Incidence.Program α M V D₀ b Aux g.d) (i : Nat) :=
  (W.agenda.poll l t).request i

variable {l : Y} {d₀ : Bid p M V}

theorem active (k : W.pointAt l t i j) :
    ∃ d, W.launch l t i j d ∧ Shots.ready F (W.prior l) W.delay t i j d := by
  have a : (W.send l t i).valid := k.1.2.1.1
  have h : (W.send l t i).pos=j := k.2
  rw [←h]
  exact Shots.requested a

theorem sent (h : W.launch l t i j d₀) :
    W.send l t i=Shots.report F (W.prior l) (W.author l) W.delay t i j d₀ :=
  h.writes

theorem ordered (h : W.launch l t i j d₀) :
    (W.tag l t i).order=(W.author l).decide t j d₀ :=
  congrArg Request.order (W.sent h)

theorem mode (h : W.launch l t i j d₀) :
    (W.tag l t i).order.command.mode=d₀.plan.mode := by
  rw [W.ordered h,Author.mode]

theorem flag (h : W.launch l t i j d₀) :
    (W.tag l t i).terminal=decide (d₀.plan.mode=Pay.Mode.terminalV) :=
  congrArg Request.terminal (W.sent h)

theorem general (h : W.launch l t i j d₀) :
    (W.tag l t i).general=d₀.plan.aim.general :=
  congrArg Request.general (W.sent h)

theorem value (h : W.launch l t i j d₀) :
    (W.tag l t i).correction=d₀.amount := congrArg Request.correction (W.sent h)

end Edition
end
end GSH.Mixed.Cold
