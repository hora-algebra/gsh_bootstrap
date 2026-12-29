module

public import GSH.Mixed.Geom.FlightOrigin

@[expose] public section

/-! Calibration on a chosen raw high window. The phase test
supplies a raw Flight, and the spare supplies all marker tests.
Only one of the spares must survive the exclusion tests. -/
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


variable {window origin rawAt : Nat}

def presentAt (F : Almanac T R s C L (Record D M V b Aux)) (P₀ : Pins K)
    (word : Word A) (data : Run A → Geom.Prior → Record D M V b Aux)
    (t : Incidence.Program A M V D b Aux g.d) (source origin : Nat)
    (miss : Nat → Prop) (span : Nat → Prop) (z : Int) :=
  ∃ c, Flight P₀ word s origin c ∧ z+origin=(source:Int)+c ∧
    span (K.coord word c) ∧
    ∀ e : WellFormed L t, HighOrigin P₀ word data (F.actual t e)
      (c-Trial.reach g) c c (c+Trial.reach g) source →
      hidden P₀ word data T t c c=miss

theorem at_spare
    (lane : InLane (F.actual t ok) K word data window origin source)
    (place : Places (F.actual t ok) source k span turn anchor)
    (offered : presentAt F P₀ word data t source origin miss span cut)
    (order : 0≤j₀) (test : P₀.lamp.tests g.d j₀ (script F t) cut) :
    Nonempty (Aperture F t miss source anchor (bit s turn) cut) := by
  obtain ⟨c,flight,pos,inside,fixed⟩ := offered
  have loc := lane.position flight
  have eq : (K.coord word c:Int)=cut := by omega
  rw [←eq] at test
  have high := lane.originAt flight order test
  have guard := lane.guard flight
  exact ⟨Aperture.placed high guard.1 guard.2.2 place eq inside (fixed ok high)⟩

theorem use_lane
    (lane : InLane (F.actual t ok) K word data window origin source)
    (place : Places (F.actual t ok) source k span turn anchor)
    (offered : Offered F t miss source anchor h turn J O C₀)
    (S : C₀.Spares J.requests (script F t) s.δ g.d j₀ Q)
    (lamp : P₀.lamp=B) (order : 0≤j₀) {fallback : Prop}
    (sweep : ∀ l, Q l (S.spot l) → B.tests g.d j₀ (script F t) (S.spot l) →
      presentAt F P₀ word data t source origin miss span (S.spot l) ∨ fallback) :
    (∃ (l : Fin n) (e : Aperture F t miss source anchor (bit s turn) (S.spot l)),
      FittedSpare F t miss source anchor (bit s turn) h J C₀ Q g.d j₀
        (queried O F t miss source anchor h) l (S.spot l) e) ∨ fallback := by
  apply offered _ _ _ S _
  intro l yes tests
  exact (sweep l yes tests).imp_left
    (fun z => at_spare lane place z order (by rw [lamp];exact tests))

end
end GSH.Bidding
