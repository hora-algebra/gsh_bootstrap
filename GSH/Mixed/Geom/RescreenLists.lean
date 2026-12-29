module

public import GSH.Mixed.Geom.RescreenRange

@[expose] public section

/-! Transport of complete screening lists, including the central
failed slot test. This uses both directions of the prefix comparison. -/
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

theorem back {a₀ : Beacon.Back p} (yes : (screen F t miss source anchor h).backs a₀) :
    (screen F t' miss' source anchor h).backs a₀ := by
  obtain ⟨a,k,z,rfl⟩ := yes
  exact ⟨a,(e.earlier k z).1,(e.earlier k z).2,rfl⟩

theorem backs :
    (screen F t miss source anchor h).backs=(screen F t' miss' source anchor h).backs :=
  funext fun _ => propext ⟨e.back,e.symm.back⟩

theorem old_pair (ka : a.Known L t) (kc : c.Known L t)
    (v : (screen F t miss source anchor h).earlier a c) :
    (screen F t' miss' source anchor h).earlier a c :=
  ⟨(e.earlier ka v.1).2,(e.earlier kc v.2).2⟩

theorem old_event {i : D.Item} (yes : (screen F t miss source anchor h).onWest i) :
    (screen F t' miss' source anchor h).onWest i := by
  obtain ⟨a,c,v,y,check,rfl⟩ := yes
  refine ⟨a,c,e.selected v,e.old_pair v.1.ends.1 v.1.ends.2.1 y,?_,rfl⟩
  intro l k w
  obtain ⟨a,b⟩ := e.symm.earlier k w
  exact check l a b

theorem old_list :
    (screen F t miss source anchor h).onWest=(screen F t' miss' source anchor h).onWest :=
  funext fun _ => propext ⟨e.old_event,e.symm.old_event⟩

theorem ahead {a₀ : Ahead p} (yes : (screen F t miss source anchor h).fronts a₀) :
    (screen F t' miss' source anchor h).fronts a₀ := by
  obtain ⟨a,k,z,rfl⟩ := yes
  exact ⟨a,(e.later k z).1,(e.later k z).2,rfl⟩

theorem fronts :
    (screen F t miss source anchor h).fronts=(screen F t' miss' source anchor h).fronts :=
  funext fun _ => propext ⟨e.ahead,e.symm.ahead⟩

theorem new_pair (ka : a.Known L t) (kc : c.Known L t)
    (v : (screen F t miss source anchor h).later a c) :
    (screen F t' miss' source anchor h).later a c :=
  ⟨(e.later ka v.1).2,(e.later kc v.2).2⟩

theorem new_event {i : D.Item} (yes : (screen F t miss source anchor h).onEast i) :
    (screen F t' miss' source anchor h).onEast i := by
  obtain ⟨a,c,v,y,check,rfl⟩ := yes
  refine ⟨a,c,e.selected v,e.new_pair v.1.ends.1 v.1.ends.2.1 y,?_,rfl⟩
  intro l k w
  obtain ⟨a,b⟩ := e.symm.later k w
  exact check l a b

theorem new_list :
    (screen F t miss source anchor h).onEast=(screen F t' miss' source anchor h).onEast :=
  funext fun _ => propext ⟨e.new_event,e.symm.new_event⟩

theorem middle (yes : (screen F t miss source anchor h).middle) :
    (screen F t' miss' source anchor h).middle := by
  obtain ⟨a,c,v,y,check⟩ := yes
  have other := e.selected v
  have ka := other.1.ends.1
  have kc := other.1.ends.2.1
  refine ⟨a,c,other,⟨fun w => y.1 (e.symm.old_pair ka kc w),
    fun w => y.2 (e.symm.new_pair ka kc w)⟩,?_⟩
  intro l k w
  rcases w with early|late
  · obtain ⟨a,b⟩ := e.symm.earlier k early
    exact check l a (Or.inl b)
  obtain ⟨a,b⟩ := e.symm.later k late
  exact check l a (Or.inr b)

end Rescreen
end
end GSH.Bidding
