module

public import GSH.Mixed.Geom.WestScreen

@[expose] public section

/-! The left test recovers the whole set of old raw
partners and every target tested against that set. -/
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
variable {ok : Tape.WellFormed L t}
variable {t' : Incidence.Program A M V D b Aux g.d}
  {ok' : Tape.WellFormed L t'} {word' : Word A}
  {data' : Run A → Geom.Prior → Record D M V b Aux}
  {miss' : Nat → Prop} {source' anchor' left' right' : Nat}
  {a' c' m' : PortRef A M V D b Aux g.d}
  {u₀ : Panel K word T t} {u₁ : Panel K word' T t'}


namespace WestReading
variable (seen : WestReading F t t' source)
include seen

theorem back {r : Beacon.Back p} (e : (departing F t source h).backs r) :
    (departing F t' source h).backs r := by
  obtain ⟨a,k,y,rfl⟩ := e
  exact ⟨a,k.from_smooth seen.same y.1,seen.old _ y,rfl⟩

theorem event {r : D.Item} (e : (departing F t source h).onWest r) :
    (departing F t' source h).onWest r := by
  obtain ⟨a,c,⟨slot,x,y⟩,⟨l,m⟩,checks,rfl⟩ := e
  refine ⟨a,c,⟨seen.raw m.1 slot,(seen.range l.1 _).mp x,(seen.range m.1 _).mp y⟩,
    ⟨seen.old _ l,seen.old _ m⟩,?_,rfl⟩
  exact fun z k r => checks z (k.from_smooth seen.same.symm r.1) (seen.symm.old _ r)

theorem backs (h : Nat) :
    (screen F t miss source anchor h).backs=(departing F t' source h).backs :=
  funext fun _ => propext ⟨seen.back,seen.symm.back⟩

theorem events (ax : Axis F t miss source anchor) (h : Nat) :
    (screen F t miss source anchor h).onWest=(departing F t' source h).onWest := by
  rw [west_actual ax]
  exact funext fun _ => propext ⟨seen.event,seen.symm.event⟩

end WestReading
end
end GSH.Bidding
