module

public import GSH.Mixed.Geom.Assessed
public import GSH.Mixed.Geom.VisibleRuns
public import GSH.Dispatch.Sites

@[expose] public section

/-! The mask of unresolved outputs is fixed before requesting
the physical spares. A valid placement identifies it exactly,
even though the coordinates of the two arms can vary. -/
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


variable {past future : Run A → Prop}

def unresolved (K : Geom.Control R) (word : Word A)
    (data : Run A → Geom.Prior → Record D M V b Aux)
    (T : Action A M V) (t : Incidence.Program A M V D b Aux g.d)
    (past future : Run A → Prop) (i : Nat) :=
  ∃ u : Panel K word T t, u.Actual data ∧ u.frame.kind≠.passive ∧
    ¬past u.run ∧ ¬future u.run ∧ u.ref.output=i

theorem fixed_mask
    (high : HighOrigin P₀ word data (F.actual t ok) start left right finish source)
    (before : ∀ f, LiveRun K word f → (f.hi<left ↔ past f))
    (later : ∀ f, LiveRun K word f → (right<f.lo ↔ future f)) :
    hidden P₀ word data T t left right=unresolved K word data T t past future := by
  funext i
  apply propext
  constructor
  · rintro ⟨u,act,cross,rfl⟩
    have e := cross.central.exposed
    have live : LiveRun K word u.run := ⟨u.ok.run,cross.central.active⟩
    have := e.before
    have := e.order
    have := e.after
    exact ⟨u,act,cross.central.active,mt (before _ live).mpr (by omega),
      mt (later _ live).mpr (by omega),rfl⟩
  rintro ⟨u,act,active,x,y,rfl⟩
  have live : LiveRun K word u.run := ⟨u.ok.run,active⟩
  rcases high.classify act active with lo|hi|c
  · exact (x ((before _ live).mp lo)).elim
  · exact (y ((later _ live).mp hi)).elim
  exact ⟨u,act,c,rfl⟩

theorem fixed_ordinary
    (ordinary : NoPrefix K word left) :
    hidden P₀ word data T t left left=(fun _ => False) := by
  funext i
  apply propext
  refine iff_false_intro ?_
  rintro ⟨u,_,cross,_⟩
  have c := cross.central
  have := ordinary.excludes c.exposed.trueRun c.exposed.before
  have := c.far
  omega

theorem fixed_stretch
    (high : HighOrigin P₀ word data (F.actual t ok) start left left finish source)
    {u : Run A} (inside : Interior R word u left) :
    hidden P₀ word data T t left left=unresolved K word data T t
      (fun v => v.Before u) (fun v => u.Before v) :=
  fixed_mask high (inside.lists (K:=K)).earlier inside.lists.later

theorem fixed_extra
    (high : HighOrigin P₀ word data (F.actual t ok) start left left finish source)
    {u : Run A} (sweep : RawSweep K word s i j k) (lo : j≤left) (hi : left≤j+k)
    (yes : u.Yes R word 0) (prior : u.lo≤left) (next : left+2*g.d≤u.hi) :
    hidden P₀ word data T t left left=unresolved K word data T t
      (fun v => v.hi<j) (fun v => j<v.lo ∧ v≠u) := by
  have both := sweep.extra_lists lo hi yes prior next
  exact fixed_mask high both.earlier both.later

end
end GSH.Bidding
