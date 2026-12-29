module

public import GSH.Mixed.Geom.SpareLift

@[expose] public section

/-! The selected physical point comes with its original word,
both true arm tests, and the simultaneous response needed only
on an actual crossing declaration. -/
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

theorem Aperture.complete_iff (e : Aperture F t miss source anchor θ cut) :
    e.complete (B:=B) Z h ↔
    (screen F t miss source anchor h).Clear (B:=B) (s:=s) (R:=R)
      Z (viewAt F t h anchor) source anchor cut := by
  unfold complete paidOff panelScreen
  rw [e.mask,e.place,e.value]

structure WinningFlight (F : Almanac T R s C L (Record D M V b Aux))
    (P₀ : Pins K) (word : Word A) (data : Run A → Geom.Prior → Record D M V b Aux)
    (t : Incidence.Program A M V D b Aux g.d) (ok : WellFormed L t)
    (source window origin : Nat) (anchor h : Nat) (turn : Bool)
    (J : Instructions D M V) (O : Dispatch.Lists p) (C₀ : Dispatch.Clock D a₀)
    (Q : Fin n → Int → Prop) (j₀ : Int) (l : Fin n) (c : Nat) : Prop where
  lane : InLane (F.actual t ok) K word data window origin source
  flight : Flight P₀ word s origin c
  assessed : Assessed F P₀ word data t source (c-Trial.reach g) c c
    (c+Trial.reach g) (bit s turn)
  arms : Trial.Band P₀ (Trial.high lane.offer (lane.placed flight))
  offer : arrivalAt F K word t c (bit s turn)=anchor
  clear : paidOff F (B:=B) C₀.coarse P₀ word data t source c c (bit s turn) h
  taken : Q l (K.coord word c)
  tests : B.tests g.d j₀ (script F t) (K.coord word c)
  order : J.shows O source anchor l (Compass.ray B R.letter t) (K.coord word c)
  fixed : ∀ u, Mix.Microscopic.Next (Compass.ray B R.letter t) (K.coord word c) u →
    (s.δ:Int)≤5*(u-K.coord word c) → C₀.fixed (J.requests l) (K.coord word c) u

theorem winner
    (lane : InLane (F.actual t ok) K word data window origin source)
    (place : Places (F.actual t ok) source k span turn anchor)
    (offered : Offered F t miss source anchor h turn J O C₀)
    (S : C₀.Spares J.requests (script F t) s.δ g.d j₀ Q)
    (lamp : P₀.lamp=B) (order : 0≤j₀) {fallback : Prop}
    (sweep : ∀ l, Q l (S.spot l) → B.tests g.d j₀ (script F t) (S.spot l) →
      presentAt F P₀ word data t source origin miss span (S.spot l) ∨ fallback) :
    (∃ l c, (K.coord word c:Int)=S.spot l ∧
      WinningFlight F P₀ word data t ok source window origin anchor h turn J
        (queried O F t miss source anchor h) C₀ Q j₀ l c) ∨ fallback := by
  by_cases bad : fallback
  · exact .inr bad
  obtain ⟨l,e,ok₀⟩ := (use_lane lane place offered S lamp order sweep).resolve_right bad
  obtain ⟨c,flight,pos,inside,fixed⟩ := (sweep l ok₀.taken ok₀.tests).resolve_right bad
  have loc := lane.position flight
  have eq : (K.coord word c:Int)=S.spot l := by omega
  have tests : P₀.lamp.tests g.d j₀ (script F t) (K.coord word c) := by
    rw [eq,lamp]
    exact ok₀.tests
  have origin₀ := lane.originAt flight order tests
  have guard := lane.guard flight
  have anchor₀ : arrivalAt F K word t c (bit s turn)=anchor := place.offer _ inside
  refine .inl ⟨l,c,eq,lane,flight,⟨ok,origin₀,allowed _ _,place.ready inside,
    guard.1,guard.2.2⟩,lane.banded flight order tests,anchor₀,?_,?_,?_,?_,?_⟩
  · unfold paidOff panelScreen
    rw [fixed ok origin₀,eq,anchor₀]
    exact (e.complete_iff).mp ok₀.clear
  · rw [eq]
    exact ok₀.taken
  · rw [eq]
    exact ok₀.tests
  · rw [eq]
    exact ok₀.order
  rw [eq]
  exact ok₀.fixed

end
end GSH.Bidding
