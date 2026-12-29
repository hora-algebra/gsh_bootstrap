module

public import GSH.Mixed.Geom.Rescreen

@[expose] public section

/-! All members tested on either side and all pilot observations
are already fixed by the selected prefix. -/
set_option autoImplicit false
namespace GSH.Bidding
open Mixed Mixed.Cold Mixed.Geom Geom.Tape Mixed.PacketSpec Incidence Beacon
open Avoider Recall Mix.Residues
open scoped Classical
noncomputable section
variable {A M V H Y Aux : Type} {T : Action A M V} {p : Param}
    {s : GSH.Sites.Scale} {g : RawScale} {R : Raw A g} {C : Code A M}
    {U : Tables p} {n b d L : Nat} {D : Ports U n}
    {w v : Journal A M (Record D M V b Aux) g.d} {i j h r q z k : Nat}
    {a c : PortRef A M V D b Aux g.d}
    {F : Almanac T R s C L (Record D M V b Aux)}
    {B : GSH.Orbit.Lamp A} {Z : D.E.Coarse B.k}
    {δ x y u v₀ x' y' : Int}
variable {t : Incidence.Program A M V D b Aux g.d} {l m : PortRef A M V D b Aux g.d}
variable {n₀ m₀ : Nat}
variable {source anchor length : Nat} {cut : Int} {vis : Int → Prop}
variable {miss : Nat → Prop}
variable {K : Geom.Control R} {P₀ : Pins K} {word : Word A}
  {data : Run A → Geom.Prior → Record D M V b Aux}
  {start left right finish θ : Nat}
  {W : Timeline T R s C L (Record D M V b Aux)}
variable {ok : Tape.WellFormed L t}
variable {t' : Incidence.Program A M V D b Aux g.d}
  {ok' : Tape.WellFormed L t'} {word' : Word A}
  {data' : Run A → Geom.Prior → Record D M V b Aux}
  {miss' : Nat → Prop} {source' anchor' left' right' : Nat}
  {a' c' m' : PortRef A M V D b Aux g.d}
  {u₀ : Panel K word T t} {u₁ : Panel K word' T t'}

open Dispatch
variable {a₀ : Orbit.Factors B} {C₀ : Dispatch.Clock D a₀}
  {d₀ j₀ : Int} {J : Instructions D M V} {Q : Fin n → Int → Prop}
  {O : Dispatch.Lists p} {I : Type} {P : Path (F.line t)} {W₀ : Intervals length}
  {post : Option Nat} {book : GSH.Control.Book I} {turn : Bool}
  {input output : V} {action : HAction p M V} {span : Nat → Prop}

variable {window origin leftAt rightAt : Nat}
  {slot : Fin n} {rawPad rawTail : Word A}
variable {H₀ L₀ : Trial.Cut A}

variable {center bound cost : Nat}


namespace Rescreen
variable (e : Rescreen F t t' miss miss' source anchor center h q)
include e

theorem known (seen : a.Known L t) (lt : a.output<q) : a.Known L t' :=
  seen.from_smooth e.text lt

theorem label (seen : a.Known L t) (lt : a.output<q) : miss a.output ↔ miss' a.output :=
  (e.former _ seen).trans (e.latter _ (e.known seen lt)).symm

theorem nearby (lo : i≤q) (lt : j<q) (k : Nat) :
    within F t i k j ↔ within F t' i k j := by
  change distance _ (clockAt F t (j-100*s.δ)) _ ↔ distance _ (clockAt F t' (j-100*s.δ)) _
  rw [e.read.cost _ lo,e.read.cost _ (by omega)]

theorem close (seen : a.Known L t) (target : aim F t miss source anchor h a.output) :
    a.output<q := by
  apply e.cutoff
  have after := e.old.later
  have low := (scale h).2.1
  have bound := Nat.mul_le_mul_right s.δ low
  rw [Nat.add_mul] at bound
  rcases target with yes|⟨_,u⟩|⟨_,u⟩
  · have := (e.old.center _ seen yes).2
    omega
  · have := u.2
    omega
  have := u.2
  omega

theorem named (seen : a.Known L t) (target : aim F t miss source anchor h a.output) :
    aim F t' miss' source anchor h a.output := by
  have lt := e.close seen target
  unfold aim
  rw [←e.label seen lt,←e.nearby e.early lt,←e.nearby e.before lt]
  exact target

theorem selected (v : (screen F t miss source anchor h).ask a c) :
    (screen F t' miss' source anchor h).ask a c :=
  ⟨e.read.raw (e.close v.1.ends.2.1 v.2.2) v.1,
    e.named v.1.ends.1 v.2.1,e.named v.1.ends.2.1 v.2.2⟩

theorem earlier (seen : a.Known L t) (u : (screen F t miss source anchor h).old a.output) :
    a.Known L t' ∧ (screen F t' miss' source anchor h).old a.output := by
  have lt := Nat.lt_of_lt_of_le u.1 e.early
  exact ⟨e.known seen lt,u.1,(e.nearby e.early lt _).mp u.2⟩

theorem later (seen : a.Known L t) (u : (screen F t miss source anchor h).new a.output) :
    a.Known L t' ∧ (screen F t' miss' source anchor h).new a.output := by
  have lt := e.cutoff u.2.2.2
  exact ⟨e.known seen lt,u.1,fun k => u.2.1 ((e.label seen lt).mpr k),
    (e.nearby e.before lt _).mp u.2.2⟩

theorem shown (v : viewAt F t h anchor x) : viewAt F t' h anchor x := by
  obtain ⟨i,rfl,lo,live,hi⟩ := v
  have limit := Nat.mul_le_mul_right s.δ (Nat.le_trans (Nat.le_add_right _ 2000) (scale h).2.1)
  have lt : i<q := by
    apply Nat.lt_of_not_ge
    intro no
    have k := (F.line t).ordered s.δ no
    have u := e.deep
    unfold clockAt at u
    omega
  refine ⟨i,rfl,lo,⟨Nat.lt_trans lt e.marks.other,
    (e.marks.same _ (Nat.le_of_lt lt)).symm.trans live.2⟩,?_⟩
  change clockAt F t' i≤clockAt F t' anchor+_
  rw [←e.read.cost i (Nat.le_of_lt lt),←e.read.cost _ e.before]
  exact hi

theorem views : viewAt F t h anchor=viewAt F t' h anchor :=
  funext fun _ => propext ⟨e.shown,e.symm.shown⟩

end Rescreen
end
end GSH.Bidding
