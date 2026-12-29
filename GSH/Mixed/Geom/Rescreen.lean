module

public import GSH.Mixed.Geom.SoftRenew

@[expose] public section

/-! Recovery of the literal crossing test from a pair of retained
port coordinates. All high trial readings agree on a long prefix
when the charged clock reaches beyond the screened window. -/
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


def Located (t : Incidence.Program A M V D b Aux g.d) (L : Nat)
    (miss : Nat → Prop) (source center : Nat) :=
  ∀ a : PortRef A M V D b Aux g.d, a.Known L t →
    (miss a.output ↔ source<a.output ∧ a.input≤center)

theorem Assessed.located (old : Assessed F P₀ word data t source start left right finish θ) :
    Located t L (hidden P₀ word data T t left right) source (K.coord word right) := by
  intro a known
  have pos : 0<L := by have := F.space.facts;omega
  obtain ⟨u,act,active,rfl⟩ := Panel.at_ref old.high.text old.high.fit pos known
  constructor
  · intro marked
    have hit := (Bridge.middle act active).mp marked
    refine ⟨(old.axis.center _ known marked).1,?_⟩
    rw [u.ref_positions.1]
    have := hit.inside
    omega
  rintro ⟨after,prior⟩
  apply Classical.byContradiction
  intro no
  have late := (Bridge.future old.high act active).mp ⟨after,no⟩
  have far := (old.high.east act active late).1
  rw [u.ref_positions.1] at prior
  unfold Panel.nominalStart at far
  omega

structure Rescreen (F : Almanac T R s C L (Record D M V b Aux))
    (t t' : Incidence.Program A M V D b Aux g.d)
    (miss miss' : Nat → Prop) (source anchor center h q : Nat) : Prop where
  old : Axis F t miss source anchor
  new : Axis F t' miss' source anchor
  former : Located t L miss source center
  latter : Located t' L miss' source center
  text : Smooth R.letter t t' q
  marks : (F.line t).Exposed (F.line t') q
  site : (F.line t).site q
  span : clockAt F t source+(spread h+500)*s.δ<clockAt F t q

namespace Rescreen
variable (e : Rescreen F t t' miss miss' source anchor center h q)
include e

theorem read : WestReading F t t' q :=
  ⟨e.text,fun _ le => e.marks.clock e.site le⟩

theorem early : source≤q := by
  apply Nat.le_of_not_gt
  intro no
  have k : clockAt F t q≤clockAt F t source := (F.line t).ordered _ (Nat.le_of_lt no)
  have := e.span
  omega

theorem symm : Rescreen F t' t miss' miss source anchor center h q := by
  refine ⟨e.new,e.old,e.latter,e.former,e.text.symm,e.marks.symm,
    (e.marks.same _ (Nat.le_refl _)).symm.trans e.site,?_⟩
  rw [←e.read.cost source e.early,←e.read.cost q (Nat.le_refl _)]
  exact e.span

theorem deep : clockAt F t anchor+spread h*s.δ+100*s.δ<clockAt F t q := by
  have := e.old.soon
  have z := e.span
  rw [Nat.add_mul] at z
  omega

theorem before : anchor≤q := by
  apply Nat.le_of_not_gt
  intro no
  have k : clockAt F t q≤clockAt F t anchor := (F.line t).ordered _ (Nat.le_of_lt no)
  have := e.deep
  omega

theorem cutoff (k : bill F t i≤clockAt F t anchor+spread h*s.δ) : i<q := by
  apply Nat.lt_of_not_ge
  intro lo
  have p : clockAt F t q≤clockAt F t i := (F.line t).ordered _ lo
  have u : clockAt F t i≤bill F t i+(i-(i-100*s.δ)) :=
    (F.line t).at_most _ (Nat.sub_le i _)
  have := e.deep
  omega

end Rescreen
end
end GSH.Bidding
