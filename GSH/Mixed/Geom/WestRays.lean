module

public import GSH.Mixed.Geom.WestLetter

@[expose] public section

/-! The sender can test for the existence of a fully readable
microscopic marker, and read its address, using literal letters
up to the cut. Negative starting offsets cause no ambiguity. -/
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


open Mix.Microscopic

def SameRay (M M' : Int → Prop) (c k : Int) :=
  ∀ h t, t≤c-k → (Next M h t ↔ Next M' h t)

theorem ray_of_words {e : A} (B : GSH.Orbit.Lamp A)
    (same : ∀ z, z<cut → High.line e (letters t) z=High.line e (letters t') z) :
    SameRay (Compass.ray B e t) (Compass.ray B e t') cut B.k := by
  intro h j lo
  exact ⟨fun nx => Mix.Terminal.actual_next B.future nx (r:=cut)
    (fun i _ lt => (same i lt).symm) (by omega),
    fun nx => Mix.Terminal.actual_next B.future nx (r:=cut)
      (fun i _ lt => same i lt) (by omega)⟩

namespace SameRay
variable {A₀ : Type} {M₀ M₁ : Int → Prop} {k₀ : Int}
    {J : Channel A₀ b n} {Z₀ : J.Coarse k₀} (same : SameRay M₀ M₁ cut k₀)
include same

theorem evident : Channel.evident M₀ x cut k₀ ↔ Channel.evident M₁ x cut k₀ := by
  constructor
  · rintro ⟨t,u,e⟩
    exact ⟨_,(same _ _ e).mp u,e⟩
  rintro ⟨t,u,e⟩
  exact ⟨_,(same _ _ e).mpr u,e⟩

theorem direct (v : J.Raw) :
    J.earlier M₀ Z₀ δ x cut v ↔ J.earlier M₁ Z₀ δ x cut v := by
  unfold Channel.earlier
  rw [same.evident]
  apply or_congr _ Iff.rfl
  constructor
  · rintro ⟨t,u,e,w⟩
    exact ⟨_,(same _ _ e).mp u,e,w⟩
  rintro ⟨t,u,e,w⟩
  exact ⟨_,(same _ _ e).mpr u,e,w⟩

omit same in
theorem west (same : SameRay M₀ M₁ cut B.k)
    (J₀ : D.Item) {test : Prop} :
    D.atWest cut δ M₀ Z J₀ test ↔ D.atWest cut δ M₁ Z J₀ test := by
  unfold Ports.atWest Channel.reject
  cases e : J₀.onRight with
  | some => rfl
  | none => simp only [Channel.earlierSet,same.direct]

end SameRay
end
end GSH.Bidding
