module

public import GSH.Vetting.Partners

@[expose] public section

set_option autoImplicit false
namespace GSH.Vetting
open Mixed Mixed.Cold Mixed.Geom Mixed.Geom.Tape Mixed.PacketSpec Avoider Recall Incidence Beacon
open scoped Classical
noncomputable section

variable {A M V Aux E : Type} {T : Action A M V} {p : Param}
    {s : GSH.Sites.Scale} {g : RawScale} {R : Raw A g} {C : Code A M}
    {d L i j k a r q m h n b origin costs anchor : Nat}
    {U : Tables p} {D : Ports U n}
    {t u : Incidence.Program A M V D b Aux g.d}
    {l z w y e v l' z' e' w' : PortRef A M V D b Aux g.d}
    {F : Almanac T R s C L (Record D M V b Aux)}
    {S : Bidding.Screen t L} {miss : Nat → Prop} {δ x x' : Int}
    {B : GSH.Orbit.Lamp A} {Z : D.E.Coarse B.k}
open Bidding
open Mix.Residues

variable {W : Control R} {pin : Pins W}
    {word word' : Word A} {o o' : Run A → Geom.Prior → Record D M V b Aux}
    {θ a' b₀ b' i' j' start finish start' finish' : Nat}
    {P₀ : Panel W word T t} {P₁ : Panel W word' T u} {pt : WellFormed L t} {pu : WellFormed L u}

abbrev Page (U : Tables p) (b : Nat) :=
  Bridging.Questions b × (PastKey U → Prop) × Partners U b

theorem listed (U : Tables p) (b : Nat) : Listed (Page U b) := by
  have k : Listed U.Point := Listed.fin _
  exact (Bridging.listed b).prod ((sets (k.sumType (k.prod ((color p).prod (mask p))))).prod
    (arrows (Gap.listed b).opt (arrows (color p) (sets k))))

def look (F : Almanac T R s C L (Record D M V b Aux))
    (W : Control R) (word : Word A) (o : Run A → Geom.Prior → Record D M V b Aux)
    (t : Incidence.Program A M V D b Aux g.d) (origin i costs : Nat) : Partners U b :=
  fun ξ u m => ∃ P : Panel W word T t, P.Actual o ∧ Bridging.front g origin P.run ∧
    partners F t i costs P.start P.frame.startTrim ξ u m

theorem exact_look (old : P₀.Actual o) (yes : Bridging.front g origin P₀.run) :
    look F W word o t origin i costs=partners F t i costs P₀.start P₀.frame.startTrim := by
  funext x y z
  apply propext
  constructor
  · rintro ⟨P,act,hit,m⟩
    have eq := old.same_run act (P₀.ok.run.unique P.ok.run (by unfold Bridging.front at *;omega))
    rwa [←eq] at m
  exact fun m => ⟨P₀,old,yes,m⟩

def page (F : Almanac T R s C L (Record D M V b Aux))
    (W : Control R) (word : Word A) (o : Run A → Geom.Prior → Record D M V b Aux)
    (t : Incidence.Program A M V D b Aux g.d) (origin i costs : Nat) : Page U b :=
  ⟨Bridging.row W word o T t L origin i,history F t i costs,look F W word o t origin i costs⟩

structure Stored (F : Almanac T R s C L (Record D M V b Aux)) (pin : Pins W)
    (word : Word A) (o : Run A → Geom.Prior → Record D M V b Aux)
    (t : Incidence.Program A M V D b Aux g.d)
    (i a b₀ costs : Nat) (val : Page U b) : Prop where
  split : Bridging.Filed W pin T word o t L i a b₀ val.1
  back : val.2.1=history F t i costs
  paired : ∀ P : Panel W word T t, P.Actual o → Crossing pin P a b₀ →
    val.2.2=partners F t i costs P.ref.input P.ref.data.val.startTrim

end
end GSH.Vetting
