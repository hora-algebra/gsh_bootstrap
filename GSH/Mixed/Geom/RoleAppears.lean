module

public import GSH.Mixed.Geom.RoleFirst
public import GSH.Boundary.Counted

@[expose] public section

/-! The true central support is determined by the shifted
physical inlet. Its activity is determined by the public or
matched count. -/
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

open GSH.Boundary

theorem clear_of (one : Occupies P₀ data B₀ left right)
    (passive : B₀.frame.kind=.passive) :
    Uncrossed (T:=T) P₀ word data W.text left right := by
  intro z act hit
  have eq := act.same_run one.actual (hit.central.on_left one.motion)
  subst z
  exact hit.central.active passive

include h
theorem appears (one : Occupies P₀ data B₀ left right)
    (active : B₀.frame.kind≠.passive) : Crossing P₀ B₀ left right := by
  have := one.cross.before;have := one.cross.after;have := one.cross.length
  exact ((h.classify one.actual active).resolve_left (by omega)).resolve_left (by omega)

include see other

theorem passive_roles (one : Occupies P₀ data B₀ left right)
    (two : Occupies P₀ data' B₁ left' right')
    (passive : B₀.frame.kind=.passive)
    (passive' : B₁.frame.kind=.passive) :
    RoleSeam L W.text W'.text (K.coord word right) (K.coord word' right') i j := by
  have no := clear_of one passive
  have none := clear_of two passive'
  exact .inl ⟨h.future no see other none,h.whole no,other.whole none⟩

open GSH.CountClock
variable {J X I Z : Type} {π : CountClock.Plan J H X} {d₀ : Nat}
    {N : CountClock.Machine π I Z d₀}
    {l₁ l₂ v₁ : N.Arm} {z₁ z₂ : Int}

theorem with_roles
    (ctrl : Counted K N) (sized : Counter.Fits N.s g)
    (div : U.total∣π.W)
    (one : Occupies P₀ data B₀ left right) (two : Occupies P₀ data' B₁ left' right')
    (l : N.Contact (B₀.run.count R) z₁ (.long l₁) (.long v₁))
    (r : N.Contact (B₁.run.count R) z₂ (.long l₂) (.long v₁))
    (ls : N.shifted l₁.tag) (ls' : N.shifted l₂.tag) (rs : N.shifted v₁.tag)
    (agree : N.plain v₁.tag=false → l₁.tag=v₁.tag ∧ l₂.tag=v₁.tag)
    (core : N.Pair l₁ v₁ → N.Pair l₂ v₁ → B₀.run.q=B₁.run.q → B₀.ref.CoreEq B₁.ref) :
    RoleSeam L W.text W'.text (K.coord word right) (K.coord word' right') i j := by
  obtain ⟨k₀,_⟩ := ctrl.compatible (U:=B₀) (U':=B₁) l r ls ls' rs agree
  have kind : B₀.frame.kind=B₁.frame.kind := B₀.bits.1.trans (k₀.trans B₁.bits.1.symm)
  by_cases silent : B₀.frame.kind=.passive
  · exact h.passive_roles other see one two silent (kind.symm.trans silent)
  have live := h.appears one silent
  have next := other.appears two (by rwa [←kind])
  have no : N.plain v₁.tag=false := Bool.eq_false_iff.mpr fun yes =>
    silent (B₀.bits.1.trans (ctrl.passive (U:=B₀) (l.plain ls rs yes)))
  obtain ⟨u,v⟩ := agree no
  have ord := l.pair u
  have adj := r.pair v
  have eq := ord.agrees l.equation adj r.equation
  have turn : U.total∣(g.period:Int) := by
    rw [sized.period]
    exact Int.dvd_trans div N.s.controls
  have shift := core ord adj (edgeOf see.slide live next).period
  exact .inr ⟨_,_,h.first_middle other see one.actual live two.actual next kind
    (by rw [ctrl.trim,ctrl.trim];exact eq.2.2.1) shift turn (down eq.2.2.2.1 div)⟩

end HighOrigin
end
end GSH.Mixed.Geom

