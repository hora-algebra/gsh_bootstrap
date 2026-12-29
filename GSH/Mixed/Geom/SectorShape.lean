module

public import GSH.Mixed.Geom.SectorBare

@[expose] public section

/-! The restart at the midpoint reaches across the entire window. -/
set_option autoImplicit false
namespace GSH.Relocation
open GSH.Mixed GSH.Mixed.Geom Geom.Tape GSH.Avoider GSH.Recall GSH.Mixed.Cold
open scoped Classical
noncomputable section
variable {α β M D V : Type} {d L : Nat} {g : RawScale} {s : GSH.Sites.Scale}

open GSH.Incidence GSH.Mixed.PacketSpec
variable {p : Param} {U : GSH.Beacon.Tables p} {n b : Nat}
  {D₀ : GSH.Beacon.Ports U n} {Aux : Type}
  {T : Action α M V} {R : Raw α g} {C : Code α M}
  {F : Almanac T R s C L (Record D₀ M V b Aux)}
  {w v : Journal α M (Record D₀ M V b Aux) g.d}
  {i j k q r m : Nat}

open Journal Hot
variable {t t' x y : Incidence.Program α M V D₀ b Aux g.d}

variable {J : Dispatching F} {E : Ledger F} {A : AuditCap α M (Record D₀ M V b Aux) g.d}
    {u : Start p M V} {d₀ : Bid p M V}
variable {B : Stored p M V} {r₀ : Claim p M V A}
    {X : Type} {phi : AnswerKey p M V A → Incidence.Program α M V D₀ b Aux g.d →
      Incidence.Program α M V D₀ b Aux g.d → X}

variable {S S₁ S₂ : RegisterState α M V D₀ b Aux g.d} {z₀ : Mandate p M V}

open GSH.Dispatch Cold.Dossier
variable {fin : F.Final} {hv : Listed V}
  {s₀ : GSH.Control.Scales} {Θ η budget extra window : Nat}
  {K : Geom.Control R} {word : Word α}
  {o : Geom.Run α → Geom.Prior → Record D₀ M V b Aux}
  {P Q Z : Incidence.Program α M V D₀ b Aux g.d}
  {a a' c c' i' l : Nat}

namespace MainWindow
variable (e : MainWindow F K word o window (P++Q))
    (base : Base L P Q (middle K word window))
include e base

theorem west : headAt P≤K.coord word window := by
  rcases base.first with h|⟨a,k,eq,d⟩
  · omega
  apply Nat.le_of_not_gt
  intro bad
  have := base.early
  unfold middle at this
  have no := e.quiet k (by omega) (by omega)
  simp [no] at d

theorem margin : headAt P+2*s.δ≤middle K word window := by
  have := e.west base
  have := e.size
  have := F.space.long
  have := F.space.large
  have r := g.room
  have m := Nat.le_mul_of_pos_right g.base g.positive
  simp only [Nat.mul_assoc] at r
  unfold middle
  omega

theorem span : SoftZone L (P++Q) (headAt P) (K.coord word window+20*g.G) := by
  intro a k left right
  by_cases early : a.output<middle K word window
  · exact base.clear k left early
  have := reachPositive g
  unfold middle at early
  exact e.quiet k (by unfold Trial.reach at this;omega) right

theorem limit : K.coord word window+20*g.G≤headAt P+headAt (cutSeal Q).1 :=
  (e.span base).cut base.right F.length_pos e.ruler.2

theorem past : SamePast (P++Q) (P++(cutSeal Q).1) (K.coord word window+20*g.G) := by
  refine ⟨_,(cutSeal Q).2,[],?_,(List.append_nil _).symm,?_⟩
  · rw [List.append_assoc,combined]
  change _≤headAt _
  rw [head_advance]
  exact e.limit base

theorem nonempty : (cutSeal Q).1≠[] := by
  have := e.west base
  have := reachPositive g
  have hi := e.limit base
  intro eq
  rw [eq,show headAt ([] : Incidence.Program α M V D₀ b Aux g.d)=0 from rfl] at hi
  unfold Trial.reach at *
  omega

theorem shift (fin : F.Final) (endAt : Boundary.AtLast F) (old : History L Z) :
    Late F (P++(cutSeal Q).1) (Z++(cutSeal Q).1) (headAt P) (headAt Z) :=
  Late.restart fin endAt base.left old.1 base.right.split.1 (e.nonempty base)

end MainWindow
end
end GSH.Relocation

