module

public import GSH.Mixed.Geom.EastCost

@[expose] public section

/-! The first-site anchor and all visible-site probes translate
as physical readings even if the cut histories disagree. -/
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
variable {W' : Timeline T R s C L (Record D M V b Aux)} {i' j' : Nat}
namespace Reading
variable (h₀ : Shield W W' i i')
include h₀


theorem visible (e : shown W.line s.δ h (W.offer i θ) x) :
    shown W'.line s.δ h (W'.offer i' θ) (x+((i':Int)-i)) := by
  obtain ⟨j,rfl,le,⟨lt,site⟩,early⟩ := e
  change j<W.stop at lt
  have late : i+s.δ+200*s.R≤j := by have := low W i θ;omega
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show i≤j by omega)
  have same := Shield.offer_same θ h₀
  have := h₀.stop
  refine ⟨i'+k,by omega,by omega,⟨show i'+k<W'.stop by omega,h₀.bits (by omega) site⟩,?_⟩
  have price := offer_cost h₀ (j':=i'+k) θ late (by omega)
  unfold Timeline.cost at price
  omega

theorem visible_iff (θ h : Nat) (x : Int) :
    shown W.line s.δ h (W.offer i θ) x ↔
      shown W'.line s.δ h (W'.offer i' θ) (x+((i':Int)-i)) := by
  refine ⟨visible h₀,fun e => ?_⟩
  have y := visible h₀.symm e
  rwa [show x+((i':Int)-i)+((i:Int)-i')=x by omega] at y

end Reading

theorem strict_slot (yes : strict K word data T t right a.output)
    (size : L≤80*g.base) (ok : WellFormed L t)
    (F : Almanac T R s C L (Record D M V b Aux)) :
    K.coord word right+s.δ+200*s.R≤a.output-100*s.δ := by
  obtain ⟨u,act,active,strict,e⟩ := yes
  have edge : right≤u.first := by
    have := u.ok.run.offset
    have := u.enter
    omega
  have earlier := (K.coord_mono word edge).1
  rw [act.coords.1] at earlier
  have bounds := (u.installed (A:=F.actual _ ok) rfl size active).geometry
  have := (F.actual _ ok).space.facts
  have := (F.actual _ ok).space.large
  change endAt u.left u.frame=a.output at e
  unfold Panel.start at earlier
  omega

end
end GSH.Bidding
