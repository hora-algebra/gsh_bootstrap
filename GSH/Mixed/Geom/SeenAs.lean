module

public import GSH.Mixed.Geom.TrueAfter

@[expose] public section

/-! Mates and visible weak comparisons are preserved, without
asking the first exposed support to report its input trim. -/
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


namespace SeenAs
variable (e : SeenAs L t t' x a a') (f : SeenAs L t t' x c c')
include e f

theorem mate (pos : 0<L) (met : a.Mate c L t) : a'.Mate c' L t' := by
  have old := met.order pos
  have lt := (e.moved.compare f.moved).1.mp old
  have before := e.seen'.apart f.seen' lt
  obtain ⟨eq,entry⟩ := e.after _ _ f.seen f.seen' f.moved old
  have trim : a'.data.val.endTrim=a.data.val.endTrim := by
    apply Fin.ext
    have := e.moved.output
    have hit := e.moved.right
    unfold PortRef.right at hit
    omega
  have gap : c'.input-a'.output=c.input-a.output := by
    have := e.moved.output
    omega
  refine ⟨e.seen',f.seen',before,?_⟩
  apply (Incidence.mate.iff before).mp
  rw [e.moved.kind,f.moved.kind,e.moved.saved,f.moved.saved,gap,trim,eq]
  exact (Incidence.mate.iff met.2.2.1).mpr met.2.2.2

theorem raw (pos : 0<L) (slot : RawSlot L t a c) : RawSlot L t' a' c' := by
  rcases slot with ⟨_,eq⟩|met
  · exact .inl ⟨e.seen',e.seen'.same f.seen' pos
      ((e.moved.compare f.moved).2.mp (congrArg PortRef.output eq))⟩
  exact .inr (e.mate f pos met)

theorem check {part part' : Nat → Prop}
    (checks : Screen.check t L part a c)
    (full : ∀ m' : PortRef A M V D b Aux g.d, m'.Known L t' → part' m'.output →
      ∃ m : PortRef A M V D b Aux g.d, m.Known L t ∧ part m.output ∧ Moved x m m') :
    Screen.check t' L part' a' c' := by
  intro m' k w
  obtain ⟨m,q,y,h⟩ := full _ k w
  have see := checks m q y
  rw [h.back,h.ahead,e.moved.item f.moved]
  simp only [Ports.Item.shift,U.tests_shift,U.past_shift]
  exact ⟨fun h₀ => see.1 ((h.compare e.moved).1.mpr h₀),
    fun h₀ => see.2 ((f.moved.compare h).1.mpr h₀)⟩

end SeenAs

theorem Moved.identity (a : PortRef A M V D b Aux d) : Moved 0 a a :=
  ⟨rfl,rfl,by omega,by omega,by omega⟩

end
end GSH.Bidding
