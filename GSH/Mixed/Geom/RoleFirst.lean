module

public import GSH.Mixed.Geom.RoleAcross
public import GSH.Mixed.Geom.PanelList

@[expose] public section

/-! A central support is the first later nonempty port. All
subsequent ports are in its literal tail. -/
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

variable {B₀ : Panel K word T W.text} {B₁ : Panel K word' T W'.text}
namespace HighOrigin
variable (h : HighOrigin P₀ word data W start left right finish i)
    (other : HighOrigin P₀ word' data' W' start' left' right' finish' j)
    (see : TwinSuffix T K word word' right right' data data' W.text W'.text)

include h

theorem first_role (old : B₀.Actual data) (hit : Crossing P₀ B₀ left right) :
    FirstRole L W.text i B₀.ref := by
  refine ⟨Panel.known h.fit hit.central.active,?_,?_⟩
  · have u := (h.central hit).boundary.2.1
    rw [B₀.ref_positions.2]
    unfold slot at u
    unfold Panel.stop
    omega
  intro c known later
  have pos : 0<L := by have := W.space.facts;omega
  obtain ⟨z,wit,act,rfl⟩ := Panel.at_ref h.text h.fit pos known
  rcases h.postsite wit act later with late|same
  · have := hit.central.exposed.before
    have := h.high.ordered
    have past := Panel.earlier old wit (by unfold Run.Before;omega)
    rw [B₀.ref_positions.2,z.ref_positions.2]
    exact Nat.le_trans past z.bounds.1
  rw [old.same_run wit (hit.central.unique same.central)]
  exact Nat.le_refl _

include see other

theorem first_key (key : Boundary.Key K word left)
    (key' : Boundary.Key K word' left') :
    RoleSeam L W.text W'.text (K.coord word right) (K.coord word' right') i j := by
  have no := h.key_clear key
  have none := other.key_clear key'
  exact .inl ⟨h.future no see other none,h.whole no,other.whole none⟩

theorem first_middle
    (old : B₀.Actual data) (hit : Crossing P₀ B₀ left right)
    (next : B₁.Actual data') (on : Crossing P₀ B₁ left' right')
    (kind : B₀.frame.kind=B₁.frame.kind)
    (trim : K.trim (B₀.run.count R)=K.trim (B₁.run.count R))
    (core : B₀.ref.CoreEq B₁.ref)
    (div : U.total∣(g.period:Int))
    (res : (B₀.run.count R:Int)%U.total=(B₁.run.count R:Int)%U.total) :
    RoleMiddle L W.text W'.text (K.coord word right) (K.coord word' right') i j B₀.ref B₁.ref := by
  have stop := hit.stop_eq on see.slide kind trim
  refine ⟨h.first_role old hit,other.first_role next on,⟨kind,core,
    hit.left_residue on see.slide div res,stop,hit.trims on see.slide kind trim⟩,?_,?_⟩
  · have := W.space.facts;omega
  have same := hit.remainder on see.slide kind trim old next see.data
  have full := B₁.text
  rw [←same] at full
  obtain ⟨r⟩ := B₀.output.display W.syntax_ok
  exact ⟨B₀.left++B₀.frame.emit,B₁.left++B₁.frame.emit,_,B₀.text,full,r.suffix_ok,B₀.prefix_size,by
    rw [B₀.prefix_size,B₁.prefix_size];exact stop⟩

end HighOrigin
end
end GSH.Mixed.Geom

