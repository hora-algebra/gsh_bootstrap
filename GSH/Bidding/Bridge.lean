module

public import GSH.Bidding.Across

@[expose] public section

/-! Literal side classification of an actual low target.
Neither cost reference depends on which spare is inspected. -/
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
variable {P Q : Line} {n₀ m₀ : Nat}
variable {source anchor length : Nat} {cut : Int} {vis : Int → Prop}
variable {miss : Nat → Prop}
variable {K : Geom.Control R} {P₀ : Pins K} {word : Word A}
  {data : Run A → Geom.Prior → Record D M V b Aux}
  {start left right finish θ : Nat}
  {W : Timeline T R s C L (Record D M V b Aux)}
variable {ok : Tape.WellFormed L t} {u : Panel K word T t}
namespace Bridge
variable (high : HighOrigin P₀ word data (F.actual t ok) start left right finish source)
    (act : u.Actual data) (active : u.frame.kind≠.passive)
include high

theorem before (a₀ : a.Known L t) :
    a.atSlot s<source ↔ a.output<source := by
  refine ⟨fun lo => Nat.lt_of_not_ge ?_,fun lt => Nat.lt_of_le_of_lt (Nat.sub_le _ _) lt⟩
  intro le
  obtain ⟨z,f,v₁,k,_,e,_⟩ := Spot.installed (A:=F.actual _ ok) a₀
  unfold PortRef.atSlot at lo
  rw [←e] at lo le
  have lt : slot s z f<source := lo
  exact k.void (Nat.le_of_lt (Nat.lt_trans k.slot_before.1 lt))
    (Nat.lt_of_le_of_lt le k.slot_before.2.2) high.site

theorem separate (a₀ : a.Known L t) :
    source<a.atSlot s ↔ source<a.output := by
  refine ⟨fun l => Nat.lt_of_lt_of_le l (Nat.sub_le _ _), fun early => Nat.lt_of_not_ge ?_⟩
  intro le
  obtain ⟨z,f,v₁,k,_,e,_⟩ := Spot.installed (A:=F.actual _ ok) a₀
  unfold PortRef.atSlot at le
  rw [←e] at le early
  have later : slot s z f≤source := le
  exact k.void (Nat.le_trans (Nat.le_of_lt k.slot_before.1) later)
    (Nat.lt_trans early k.slot_before.2.2) high.site

include act active

theorem past : u.ref.output<source ↔ u.run.hi<left := by
  rw [←before high (Panel.known high.fit active)]
  refine ⟨fun e => ?_,fun earlier => high.early_slot act active earlier⟩
  rcases high.side act active with f|⟨_,lt⟩|⟨_,lt⟩
  · exact f.1
  · exact (Nat.lt_asymm lt e).elim
  exact (Nat.lt_asymm lt e).elim

omit high in
theorem middle : hidden P₀ word data T t left right u.ref.output ↔ Crossing P₀ u left right := by
  refine ⟨?_,fun x => ⟨u,act,x,rfl⟩⟩
  rintro ⟨v,y,k,z⟩
  have a : v.frame.kind≠.passive := by rw [v.bits.1];exact k.central.active
  rwa [act.unique_stop y active a (Eq.symm z)]

theorem future : source<u.ref.output ∧ ¬hidden P₀ word data T t left right u.ref.output ↔
    right<u.run.lo := by
  rw [←separate high (Panel.known high.fit active),middle act active]
  refine ⟨?_,fun late => ⟨(high.east act active late).2.2,fun z => ?_⟩⟩
  · rintro ⟨lt,no⟩
    rcases high.side act active with f|f|f
    · exact (Nat.lt_asymm f.2 lt).elim
    · exact f.1
    exact (no f.1).elim
  have := z.central.exposed.before
  have := z.central.exposed.order
  omega

theorem old :
    (screen F t (hidden P₀ word data T t left right) source anchor h).old u.ref.output ↔
    u.run.hi<left ∧ within F t source (spread h) u.ref.output :=
  and_congr (past high act active) Iff.rfl

theorem new :
    (screen F t (hidden P₀ word data T t left right) source anchor h).new u.ref.output ↔
    right<u.run.lo ∧ within F t anchor (spread h) u.ref.output := by
  rw [←future high act active]
  exact and_assoc.symm

end Bridge
end
end GSH.Bidding
