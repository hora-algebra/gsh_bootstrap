module

public import GSH.Mixed.Geom.WestTransfer

@[expose] public section

/-! A receiver admits precisely the strict future declarations
for comparisons, with distance based at the physical offer.
An active support touching the cut is intentionally absent. -/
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


def strict (K : Geom.Control R) (word : Word A)
    (data : Run A → Geom.Prior → Record D M V b Aux)
    (T : Action A M V) (t : Incidence.Program A M V D b Aux g.d)
    (right i : Nat) :=
  ∃ u : Panel K word T t, u.Actual data ∧ u.frame.kind≠.passive ∧ right<u.run.lo ∧
    u.ref.output=i

def arriving (F : Almanac T R s C L (Record D M V b Aux))
    (K : Geom.Control R) (word : Word A)
    (data : Run A → Geom.Prior → Record D M V b Aux)
    (t : Incidence.Program A M V D b Aux g.d) (right anchor h : Nat) : Screen t L where
  old _ := False
  new i := strict K word data T t right i ∧ within F t anchor (spread h) i
  select x y := within F t anchor (short h) x ∧ within F t anchor (short h) y
  order _ _ false _ := false.elim

namespace Bridge
variable (high : HighOrigin P₀ word data (F.actual t ok) start left right finish source)
include high

theorem strict_iff (seen : a.Known L t) :
    strict K word data T t right a.output ↔
      source<a.output ∧ ¬hidden P₀ word data T t left right a.output := by
  constructor
  · rintro ⟨u,act,y,hi,e⟩
    rw [←e]
    exact (future high act y).mpr hi
  obtain ⟨u,act,active,rfl⟩ := Panel.at_ref high.text high.fit (by
    have := (F.actual _ ok).space.facts
    omega) seen
  exact fun h => ⟨_,act,active,(future high act active).mp h,rfl⟩

theorem new_iff (seen : a.Known L t) :
    (screen F t (hidden P₀ word data T t left right) source anchor h).new a.output ↔
      (arriving F K word data t right anchor h).new a.output := by
  change _ ∧ _ ∧ _ ↔ strict K word data T t right a.output ∧ _
  rw [strict_iff high seen,and_assoc]

theorem east_select (seen : a.Known L t) (yes : strict K word data T t right a.output) :
    aim F t (hidden P₀ word data T t left right) source anchor h a.output ↔
      within F t anchor (short h) a.output := by
  obtain ⟨hi,no⟩ := (strict_iff high seen).mp yes
  refine ⟨?_,fun z => .inr (.inr ⟨hi,z⟩)⟩
  rintro (e|⟨lt,_⟩|⟨_,e⟩)
  · exact (no e).elim
  · exact (Nat.lt_asymm lt hi).elim
  exact e

theorem front_actual (anchor h : Nat) :
    (screen F t (hidden P₀ word data T t left right) source anchor h).fronts=
    (arriving F K word data t right anchor h).fronts := by
  funext f
  apply propext
  constructor
  · rintro ⟨a,k,e,rfl⟩
    exact ⟨_,k,(new_iff high k).mp e,rfl⟩
  rintro ⟨a,k,e,rfl⟩
  exact ⟨_,k,(new_iff high k).mpr e,rfl⟩

theorem east_actual (anchor h : Nat) :
    (screen F t (hidden P₀ word data T t left right) source anchor h).onEast=
    (arriving F K word data t right anchor h).onEast := by
  funext v
  apply propext
  constructor
  · rintro ⟨a,c,⟨r,h₁,h₂⟩,l,f,e⟩
    have h₀ := (new_iff high r.ends.1).mp l.1
    have h₃ := (new_iff high r.ends.2.1).mp l.2
    exact ⟨a,c,⟨r,(east_select high r.ends.1 h₀.1).mp h₁,
      (east_select high r.ends.2.1 h₃.1).mp h₂⟩,⟨h₀,h₃⟩,
      fun m k u => f m k ((new_iff high k).mpr u),e⟩
  rintro ⟨a,c,⟨r,h₁,h₂⟩,l,f,e⟩
  exact ⟨a,c,⟨r,(east_select high r.ends.1 l.1.1).mpr h₁,
    (east_select high r.ends.2.1 l.2.1).mpr h₂⟩,
    ⟨(new_iff high r.ends.1).mpr l.1,(new_iff high r.ends.2.1).mpr l.2⟩,
    fun m k u => f m k ((new_iff high k).mp u),e⟩

end Bridge
end
end GSH.Bidding
