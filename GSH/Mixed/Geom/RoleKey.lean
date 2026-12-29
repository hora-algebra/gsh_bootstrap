module

public import GSH.Mixed.Geom.RoleMatched

@[expose] public section

/-! High contacts with no active support in the middle. This
includes all contacts with ordinary raw keys. The unknown input
trim on the first strict active support has no effect on these
conclusions. -/
set_option autoImplicit false
namespace GSH.Mixed.Geom
open GSH.Bidding
open Cold Tape PacketSpec GSH.Incidence GSH.Beacon
open GSH.Avoider GSH.Recall GSH.Mix.Residues
open scoped Classical
noncomputable section
variable {A M V H Y Aux : Type} {T : Action A M V} {p : Param}
    {s : GSH.Sites.Scale} {g : RawScale} {R : Raw A g} {C : Code A M}
    {U : Tables p} {n b d L : Nat} {D : Ports U n}
    {w v : Journal A M (Record D M V b Aux) g.d} {i j r q z k : Nat}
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

variable {start' finish' : Nat}
    {W' : Timeline T R s C L (Record D M V b Aux)}


def Uncrossed (P₀ : Pins K) (word : Word A)
    (data : Run A → Geom.Prior → Record D M V b Aux)
    (t : Incidence.Program A M V D b Aux g.d) (left right : Nat) :=
  ∀ u : Panel K word T t, u.Actual data → ¬Crossing P₀ u left right

namespace HighOrigin
variable (h : HighOrigin P₀ word data W start left right finish i)
  (clear : Uncrossed (T:=T) P₀ word data W.text left right)
include h

theorem key_clear (key : Boundary.Key K word left) :
    Uncrossed (T:=T) P₀ word data W.text left right := by
  intro u act over
  have := (h.central over).boundary.2.1
  have past := h.exposed key act over.central.active
    (by unfold slot Panel.stop at *;omega)
  have := over.central.exposed.before
  have := h.high.ordered
  omega

include clear

theorem eastward {u : Panel K word T W.text} (act : u.Actual data)
    (active : u.frame.kind≠.passive) (later : i≤u.stop) : right<u.run.lo :=
  (h.postsite act active later).resolve_right (clear u act)


theorem whole : NoSplit L W.text i := by
  intro a c met future
  have pos : 0<L := by have := W.space.facts;omega
  obtain ⟨u,v,pair,rfl,rfl⟩ := Panel.at_mate h.text h.fit pos met
  have late := h.eastward clear pair.right pair.later future
  have earlier := (h.classify pair.left pair.active).resolve_left
    (fun west => h.not_across pair west late)
  have := h.output_new pair.left pair.active (earlier.resolve_right (clear u pair.left))
  have := h.endAt
  rw [u.ref_positions.2]
  omega

theorem future_map
    (see : TwinSuffix T K word word' right right' data data' W.text W'.text)
    (other : HighOrigin P₀ word' data' W' start' left' right' finish' j) :
    RoleMap L W.text W'.text (K.coord word right) (K.coord word' right') i j := by
  intro a known later
  have pos : 0<L := by have := W.space.facts;omega
  obtain ⟨u,x,act,rfl⟩ := Panel.at_ref h.text h.fit pos known
  obtain ⟨v,_,same⟩ := see.panels x (h.eastward clear x act later)
  refine ⟨v.ref,observedAs h.fit pos same act,?_⟩
  have := h.output_new x act (h.eastward clear x act later)
  have := same.stop; have := other.endAt
  rw [v.ref_positions.2];omega

theorem future
    (see : TwinSuffix T K word word' right right' data data' W.text W'.text)
    (other : HighOrigin P₀ word' data' W' start' left' right' finish' j)
    (clear' : Uncrossed (T:=T) P₀ word' data' W'.text left' right') :
    RoleWindow L W.text W'.text (K.coord word right) (K.coord word' right') i j :=
  ⟨by have := W.space.facts;omega,h.future_map clear see other,
    other.future_map clear' see.symm h⟩

end HighOrigin
end
end GSH.Mixed.Geom

