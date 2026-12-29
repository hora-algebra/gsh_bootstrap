module

public import GSH.Mixed.Geom.Aperture

@[expose] public section

/-! All requests on a common sweep carry the same fixed
comparison lists. The chosen spare comes with the complete
prescription and both operational arm tests. -/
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


structure FittedSpare (F : Almanac T R s C L (Record D M V b Aux))
    (t : Incidence.Program A M V D b Aux g.d) (miss : Nat → Prop)
    (source anchor θ h : Nat) (J : Instructions D M V)
    (C₀ : Dispatch.Clock D a₀) (Q : Fin n → Int → Prop) (d₀ j₀ : Int)
    (O : Dispatch.Lists p) (l : Fin n) (c : Int)
    (e : Aperture F t miss source anchor θ c) : Prop where
  clear : e.complete (B:=B) C₀.coarse h
  taken : Q l c
  tests : B.tests d₀ j₀ (script F t) c
  order : J.shows O source anchor l (Compass.ray B R.letter t) c
  fixed : ∀ u, Mix.Microscopic.Next (Compass.ray B R.letter t) c u →
    (s.δ:Int)≤5*(u-c) → C₀.fixed (J.requests l) c u

namespace Aperture
variable (e : Aperture F t miss source anchor θ cut)
include e

theorem unilateral (fin : F.Final) (yes : e.complete (B:=B) Z h) :
    sender F (B:=B) Z (e.control.westTape (e.raw.take e.west) e.west T e.labels) source h ∧
      receiver F B e.control e.raw e.labels t e.east θ h ∧
      e.comparison h :=
  ⟨(sender_actual fin e.physical.high e.physical.guard e.physical.far
      e.physical.axis).mp yes.sender,
    (receiver_actual e.physical.high).mp yes.receiver,yes.center e.physical.axis⟩

end Aperture

theorem fitted
    (sel : Chosen (catalog F t).book U P book W₀ s.δ h i q post)
    (cap : Capacity p h n s) (S : C₀.Spares J.requests (script F t) s.δ d₀ j₀ Q)
    (plan : J.For O P s.δ i q anchor post turn input output action)
    (old : O.back=(screen F t miss (P.time i) anchor h).backs)
    (new : O.ahead=(screen F t miss (P.time i) anchor h).fronts)
    (sweep : ∀ l, Aperture F t miss (P.time i) anchor (bit s turn) (S.spot l)) :
    ∃ l : Fin n, FittedSpare F t miss (P.time i) anchor (bit s turn) h J C₀ Q d₀ j₀ O
      l (S.spot l) (sweep l) := by
  have pos := cap.spares
  unfold Ports.required at pos
  obtain ⟨l,clear,taken,test,showing,fixed⟩ :=
    (sweep ⟨0,by omega⟩).axis.pass sel cap S plan old new
  exact ⟨l,(sweep l).settled h clear,taken,test,showing,fixed⟩

theorem fitted_or
    (sel : Chosen (catalog F t).book U P book W₀ s.δ h i q post)
    (cap : Capacity p h n s) (S : C₀.Spares J.requests (script F t) s.δ d₀ j₀ Q)
    (plan : J.For (queried O F t miss (P.time i) anchor h)
      P s.δ i q anchor post turn input output action)
    {fallback : Prop}
    (sweep : ∀ l, Q l (S.spot l) → B.tests d₀ j₀ (script F t) (S.spot l) →
      Nonempty (Aperture F t miss (P.time i) anchor (bit s turn) (S.spot l)) ∨ fallback) :
    (∃ (l : Fin n) (e : Aperture F t miss (P.time i) anchor (bit s turn) (S.spot l)),
      FittedSpare F t miss (P.time i) anchor (bit s turn) h J C₀ Q d₀ j₀
        (queried O F t miss (P.time i) anchor h) l (S.spot l) e) ∨ fallback := by
  by_cases bad : fallback
  · exact .inr bad
  let w (l : Fin n) := Classical.choice
    ((sweep l (S.taken l) (S.pass l)).resolve_right bad)
  obtain ⟨l,h⟩ := fitted sel cap S plan rfl rfl w
  exact .inl ⟨l,_,h⟩

end
end GSH.Bidding
