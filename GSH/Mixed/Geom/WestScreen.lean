module

public import GSH.Mixed.Geom.SeenAs
public import GSH.Mixed.Geom.SmoothSite
public import GSH.Mixed.Geom.SmoothSpot

@[expose] public section

/-! The sender's half is obtained from any continued tape
agreeing up to the departure site. Central records cannot be
compared before this site. -/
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


def departing (F : Almanac T R s C L (Record D M V b Aux))
    (t : Incidence.Program A M V D b Aux g.d) (source h : Nat) : Screen t L where
  old i := i<source ∧ within F t source (spread h) i
  new _ := False
  select x y := within F t source (short h) x ∧ within F t source (short h) y
  order _ _ _ false := false.elim

theorem west_select (ax : Axis F t miss source anchor) (seen : a.Known L t)
    (hi : a.output<source) (h : Nat) :
    aim F t miss source anchor h a.output ↔ within F t source (short h) a.output := by
  refine ⟨?_,fun z => .inr (.inl ⟨hi,z⟩)⟩
  rintro (e|⟨_,e⟩|⟨lt,_⟩)
  · exact (Nat.lt_asymm (ax.center _ seen e).1 hi).elim
  · exact e
  exact (Nat.lt_asymm lt hi).elim

theorem west_actual (ax : Axis F t miss source anchor) (h : Nat) :
    (screen F t miss source anchor h).onWest=(departing F t source h).onWest := by
  funext v
  apply propext
  constructor
  · rintro ⟨a,c,⟨r,h₁,h₂⟩,l,f,e⟩
    exact ⟨a,c,⟨r,(west_select ax r.ends.1 l.1.1 _).mp h₁,
      (west_select ax r.ends.2.1 l.2.1 _).mp h₂⟩,l,f,e⟩
  rintro ⟨a,c,⟨r,h₁,h₂⟩,l,f,e⟩
  exact ⟨a,c,⟨r,(west_select ax r.ends.1 l.1.1 _).mpr h₁,
    (west_select ax r.ends.2.1 l.2.1 _).mpr h₂⟩,l,f,e⟩

structure WestReading (F : Almanac T R s C L (Record D M V b Aux))
    (t t' : Incidence.Program A M V D b Aux g.d) (source : Nat) : Prop where
  same : Smooth R.letter t t' source
  cost : ∀ i, i≤source → clockAt F t i=clockAt F t' i

namespace WestReading

theorem of_smooth (first : Tape.WellFormed L t) (next : Tape.WellFormed L t')
    (same : Smooth R.letter t t' source) (live : source<F.stop t) (live' : source<F.stop t')
    (now : (F.line t).site source) : WestReading F t t' source := by
  refine ⟨same,fun i le => ?_⟩
  exact Timeline.Smooth.cost_eq (A:=F.actual _ first) (B:=F.actual _ next) (P:=F.P)
    (o:=F.o _) (o':=F.o _) same live live' rfl rfl now le

theorem of_common (same : SmoothSite F i w v source) :
    WestReading F (Journal.erase w) (Journal.erase v) source :=
  ⟨same.same,fun _ le => same.cost le⟩

variable (seen : WestReading F t t' source)
include seen

theorem symm : WestReading F t' t source :=
  ⟨seen.same.symm,fun i le => (seen.cost i le).symm⟩

theorem range (hi : i<source) (k : Nat) :
    within F t source k i ↔ within F t' source k i := by
  change distance _ (clockAt F t (i-100*s.δ)) _ ↔ distance _ (clockAt F t' (i-100*s.δ)) _
  rw [seen.cost source (Nat.le_refl _),seen.cost _ (by omega)]

theorem old (h : Nat) (k : (departing F t source h).old i) :
    (departing F t' source h).old i := ⟨k.1,(seen.range k.1 _).mp k.2⟩

theorem raw (hi : c.output<source) (e : RawSlot L t a c) :
    RawSlot L t' a c := by
  have := e.ends.2.2
  rcases e with ⟨k,rfl⟩|u
  · exact .inl ⟨k.from_smooth seen.same hi,rfl⟩
  exact .inr ⟨u.1.from_smooth seen.same (by omega),u.2.1.from_smooth seen.same hi,u.2.2⟩

end WestReading
end
end GSH.Bidding
