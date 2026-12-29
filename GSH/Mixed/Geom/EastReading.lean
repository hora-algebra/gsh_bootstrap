module

public import GSH.Mixed.Geom.EastSight

@[expose] public section

/-! The reference receiver and the actual receiver have
the same numerical readings at strict future outputs. -/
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


structure EastReading (F : Almanac T R s C L (Record D M V b Aux))
    (K : Geom.Control R) (word word' : Word A)
    (data data' : Run A → Geom.Prior → Record D M V b Aux)
    (t t' : Incidence.Program A M V D b Aux g.d) (right right' : Nat) : Prop where
  valid : WellFormed L t
  valid' : WellFormed L t'
  size : L≤80*g.base
  pair : TwinSuffix T K word word' right right' data data' t t'
  live : K.coord word right≤F.stop t
  stop : F.stop t+K.coord word' right'=F.stop t'+K.coord word right

def consult (F : Almanac T R s C L (Record D M V b Aux))
    (K : Geom.Control R) (word : Word A)
    (data : Run A → Geom.Prior → Record D M V b Aux)
    (t : Incidence.Program A M V D b Aux g.d) (right θ h : Nat) :=
  arriving F K word data t right
    ((F.line t).pick (GSH.Sites.front s (K.coord word right) θ)) h

namespace EastReading
variable (e : EastReading F K word word' data data' t t' right right')
include e

theorem symm : EastReading F K word' word data' data t' t right' right :=
  ⟨e.valid',e.valid,e.size,e.pair.symm,by have := e.live;have := e.stop;omega,e.stop.symm⟩

theorem shield :
    Shield (F.actual t e.valid) (F.actual t' e.valid')
      (K.coord word right) (K.coord word' right') :=
  e.pair.shield e.size e.live e.stop

theorem views (h θ : Nat) (x : Int) :
    viewAt F t h ((F.actual t e.valid).offer (K.coord word right) θ) x ↔
    viewAt F t' h ((F.actual t' e.valid').offer (K.coord word' right') θ)
      (x+((K.coord word' right':Int)-K.coord word right)) :=
  Reading.visible_iff e.shield θ h x

theorem offers (θ : Nat) :
    ((F.actual t' e.valid').offer (K.coord word' right') θ:Int)=
      (F.actual t e.valid).offer (K.coord word right) θ+
        ((K.coord word' right':Int)-K.coord word right) := by
  have := Shield.offer_same θ e.shield
  omega

theorem strict_pair (seen : a.Known L t) (yes : strict K word data T t right a.output) :
    ∃ a', SeenAs L t t' ((K.coord word' right':Int)-K.coord word right) a a' ∧
      strict K word' data' T t' right' a'.output := by
  obtain ⟨u,act,active,hi,eq⟩ := yes
  have pos : 0<L := by have := F.opening_size;omega
  have name := seen.same (Panel.known e.size active) pos eq.symm
  subst a
  obtain ⟨v,f,p⟩ := e.pair.panels act hi
  exact ⟨v.ref,observedAs e.size pos p active,v,f,
    by rw [←p.bits];exact active,p.firm.symm.strict,rfl⟩

theorem within_iff (yes : strict K word data T t right a.output)
    (yes' : strict K word' data' T t' right' a'.output)
    (m : Moved ((K.coord word' right':Int)-K.coord word right) a a')
    (θ k : Nat) :
    within F t ((F.actual t e.valid).offer (K.coord word right) θ) k a.output ↔
      within F t' ((F.actual t' e.valid').offer (K.coord word' right') θ) k a'.output := by
  have low := strict_slot yes e.size e.valid F
  have := strict_slot yes' e.size e.valid' F
  have := m.output
  have rate := Reading.offer_cost e.shield (j':=a'.output-100*s.δ) θ low (by omega)
  change bill F t a.output+clockAt F t' _=bill F t' a'.output+clockAt F t _ at rate
  unfold within distance
  omega

end EastReading
end
end GSH.Bidding
