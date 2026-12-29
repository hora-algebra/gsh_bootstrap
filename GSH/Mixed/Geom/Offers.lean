module

public import GSH.Mixed.Geom.FittedSpare

@[expose] public section

/-! Request the spare addresses before the angle and particular
point have been chosen. A failed ordinary family is charged
only to its explicitly supplied replacement option. -/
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


def Offered (F : Almanac T R s C L (Record D M V b Aux))
    (t : Incidence.Program A M V D b Aux g.d) (miss : Nat → Prop)
    (source anchor h : Nat) (turn : Bool)
    (J : Instructions D M V) (O : Dispatch.Lists p)
    (C₀ : Dispatch.Clock D a₀) :=
  ∀ (d₀ j₀ : Int) (Q : Fin n → Int → Prop)
    (S : C₀.Spares J.requests (script F t) s.δ d₀ j₀ Q)
    (fallback : Prop),
    (∀ l, Q l (S.spot l) → B.tests d₀ j₀ (script F t) (S.spot l) →
       Nonempty (Aperture F t miss source anchor (bit s turn) (S.spot l)) ∨ fallback) →
    (∃ (l : Fin n) (e : Aperture F t miss source anchor (bit s turn) (S.spot l)),
      FittedSpare F t miss source anchor (bit s turn) h J C₀ Q d₀ j₀
        (queried O F t miss source anchor h) l (S.spot l) e) ∨ fallback

theorem offers
    (sel : Chosen (catalog F t).book U P book W₀ s.δ h i q post)
    (cap : Capacity p h n s)
    (place : Placed (F.actual t ok) p (P.time i) k anchor span turn)
    (C₀ : Dispatch.Clock D a₀) (O : Dispatch.Lists p) (miss : Nat → Prop)
    (input output : V) (action : HAction p M V) :
    ∃ J : Instructions D M V,
      J.For (queried O F t miss (P.time i) anchor h) P s.δ i q anchor post
        turn input output action ∧
      Offered F t miss (P.time i) anchor h turn J O C₀ := by
  obtain ⟨J,planned⟩ := place.issue sel D (queried O F t miss (P.time i) anchor h)
    input output action
  exact ⟨J,planned,fun _ _ _ S _ valid => fitted_or sel cap S planned valid⟩

end
end GSH.Bidding
