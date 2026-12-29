module

public import GSH.Mixed.HHExpiry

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

variable {a c z : PortRef α M V D₀ b Aux g.d}


variable {q' r' j' i' : Nat} {δ : Int}
    {a' c' z' : PortRef α M V D₀ b Aux g.d}
    {m₀ m₁ : Message p}

variable {l l' : Nat}

variable {lamp : GSH.Orbit.Lamp α} {Z : D₀.E.Coarse lamp.k}
    {σ : Echo U}

variable {o : Ticket p M V} {d₁ : Bid p M V} {e : EarlierOrder p M V}
    {θ : StoredOrder p M V} {role : Control.Role} {origin close anchor hit : Nat}
    {B₁ : Booklet p β D V}

variable {h i₀ key y₀ p₀ : Nat}
namespace Dossier


theorem SignOff.accept (typed : Archive.Typed E) (one : One t) (term : Through t)
    (gap : FirstGap t k)
    (d : SignOff J E (S.script t) S.start S.first i (S.position t k) o) :
    ∃ key, S.Granted J E t key t.length (Almanac.payoff (T:=T) t k t.length o) := by
  let key := localAt S.past t i+1
  obtain ⟨e,u⟩ := receives (w:=S.past) (t:=t) d.past (Nat.le_trans d.early d.bound)
  change S.position t _=i at u
  have speaking := Speaker.fresh (E:=E) (S:=S) e
  have sl := (slot_kind _).mpr d.slot
  rw [u,sl] at speaking
  have cur : Notice.current J E (S.script t) S.start S.first .slot i (E.closeAt (S.script t) i)
      (S.position t k) o :=
    .inr ⟨sl,rfl,d.allows,d.call⟩
  obtain ⟨draw,past⟩ := (speaking.checks_before typed d.ok gap d.early).mp cur
  let b := Almanac.payoff (T:=T) t k t.length o
  have done : b.plan.mode=Pay.Mode.terminalV := (Mandate.terminal d.regular).mpr d.closes.1
  have all : J.applyFor E S.past S.start t key t.length b :=
    ⟨k,o,draw,⟨d.ok,d.regular,gap,.inr ⟨rfl,term,d.closes⟩⟩,rfl⟩
  have signal := (speaking.shown J).mpr (slot_live d.slot).1
  have time := (speaking.finalTime d.ok all one term done).mpr ⟨nofun,d.window⟩
  have a : ((S.sample J E t).request key).terminal=true := by
    rw [show (S.sample J E t).request key=_ from Dispatching.charge (A:=Capsule.still _) all]
    simp only [Shots.report,done,decide_true]
  refine ⟨key,all,signal,(terminal_checks _ _ _ signal time a (speaking.role_eq J)).mpr
    ⟨past,(speaking.checksAtEnd d.ok all one term done).mp d.ahead⟩,.inl done,?_⟩
  change S.admitted F t t.length b.plan
  rw [admitted,done]
  rfl


end Dossier
end
end GSH.Mixed.Cold

