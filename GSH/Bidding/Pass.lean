module

public import GSH.Bidding.Excluded

@[expose] public section

/-! Quantitative bounds on the visible portion. The chosen
sender can always be used for an arbitrary family of known
references satisfying the mechanical conditions. -/
set_option autoImplicit false
namespace GSH.Bidding
open Mixed Mixed.Cold Mixed.Geom Geom.Tape Mixed.PacketSpec Incidence Beacon
open Avoider Recall Mix.Residues
open scoped Classical
noncomputable section
variable {A M V Y Aux : Type} {T : Action A M V} {p : Param}
    {s : GSH.Sites.Scale} {g : RawScale} {R : Raw A g} {C : Code A M}
    {U : Tables p} {n b d L : Nat} {D : Ports U n}
    {w v : Journal A M (Record D M V b Aux) g.d} {i j h r q z k : Nat}
    {a c : PortRef A M V D b Aux g.d}
    {F : Almanac T R s C L (Record D M V b Aux)}
    {B : GSH.Orbit.Lamp A} {Z : D.E.Coarse B.k}
    {δ x y u v₀ x' y' : Int}
variable {t : Incidence.Program A M V D b Aux g.d} {l m : PortRef A M V D b Aux g.d}
variable  {n₀ m₀ : Nat}
variable {source anchor length : Nat} {cut : Int} {vis : Int → Prop}
variable {miss : Nat → Prop}
open Dispatch
variable {a₀ : Orbit.Factors B} {C₀ : Dispatch.Clock D a₀}
  {d₀ j₀ : Int} {J : Instructions D M V} {Q : Fin n → Int → Prop}
  {O : Dispatch.Lists p} {I : Type} {P : Path (F.line t)} {W : Intervals length}
  {post : Option Nat} {book : GSH.Control.Book I} {θ : Bool}
  {input output : V} {action : HAction p M V}

def script (_F : Almanac T R s C L (Record D M V b Aux))
    (t : Incidence.Program A M V D b Aux g.d) := High.line R.letter (letters t)

structure Capacity (p : Param) (h n : Nat) (s : GSH.Sites.Scale) : Prop where
  long : Opportunity.radius h<p.L.H
  targets : Screen.cap h≤p.B
  views : ∃ z, s.δ≤z*s.g ∧ 2*((short h+200)*z)+1≤p.B
  spares : Ports.required p≤n

def request (F : Almanac T R s C L (Record D M V b Aux))
    (t : Incidence.Program A M V D b Aux g.d)
    (miss : Nat → Prop) (source anchor h : Nat) :=
  (screen F t miss source anchor h).views (fun _ => viewAt F t h anchor)

namespace Axis
variable (E : Axis F t miss (P.time i) anchor)
    (sel : Chosen (catalog F t).book U P book W s.δ h i q post)
    (cap : Capacity p h n s)
include E sel cap

theorem lasts :
    Opportunity.radius h*s.δ+clockAt F t (P.time i)<clockAt F t (F.stop t) := by
  have bound : P.cost s.δ q≤clockAt F t (F.stop t) :=
    (F.line t).ordered _ (Nat.le_of_lt (P.live q sel.live))
  have large := Nat.mul_lt_mul_of_pos_right cap.long (F.measured _ E.valid).pos
  have lower := sel.selected.band.1
  change _ + P.cost s.δ i<_
  omega

theorem ample (S : C₀.Spares J.requests (script F t) s.δ d₀ j₀ Q) :
    S.Limited (request F t miss (P.time i) anchor h) := by
  obtain ⟨z,ratio,size⟩ := cap.views
  apply Screen.bounded S (E.limited cap.targets (E.lasts sel cap))
  exact (seen_bound (i:=P.time i) (h:=h) (F.measured _ E.valid) ratio
    (fun _ : Fin n => anchor) (fun _ => E.first) (fun _ => E.soon)).mono size

theorem pass (S : C₀.Spares J.requests (script F t) s.δ d₀ j₀ Q)
    (ok : J.For O P s.δ i q anchor post θ input output action)
    (old : O.back=(screen F t miss (P.time i) anchor h).backs)
    (new : O.ahead=(screen F t miss (P.time i) anchor h).fronts) :
    ∃ l : Fin n, (screen F t miss (P.time i) anchor h).Clear (B:=B) (s:=s) (R:=R)
        C₀.coarse (viewAt F t h anchor) (P.time i) anchor (S.spot l) ∧
      Q l (S.spot l) ∧ B.tests d₀ j₀ (script F t) (S.spot l) ∧
      J.shows O (P.time i) anchor l (Compass.ray B R.letter t) (S.spot l) ∧
      ∀ u, Mix.Microscopic.Next (Compass.ray B R.letter t) (S.spot l) u →
        (s.δ:Int)≤5*(u-S.spot l) → C₀.fixed (J.requests l) (S.spot l) u := by
  have see := E.ample sel cap S
  obtain ⟨l,x,g,h₀,v,u⟩ :=
    S.use _ sel ok see (Screen.watches S (E.over h) old new) cap.spares
  refine ⟨l,⟨?_,?_,x.1,x.2.1,x.2.2⟩,g,h₀,v,u⟩
  · exact ⟨l,_,old ▸ v.2.2.1⟩
  exact ⟨l,_,new ▸ v.2.2.2.1⟩

end Axis
end
end GSH.Bidding
