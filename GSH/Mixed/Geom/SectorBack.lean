module

public import GSH.Mixed.Geom.SectorShape

@[expose] public section

/-! Move the charged interval forward into the new history. Then
move every later site of the interval back to the full word. -/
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

theorem renewed (text : erase v=Z++(cutSeal Q).1)
    (pos : middle K word window+headAt Z=c+headAt P) :
    c+Trial.reach g≤headAt (erase v) ∧
    PowerBound R (erase v) c (c+Trial.reach g) := by
  have low := e.west base
  have high := e.limit base
  unfold middle at pos
  rw [text]
  constructor
  · rw [head_advance]
    unfold Trial.reach
    omega
  have h := (past_power e.power (e.past base)).strip low
  exact (h.prepend Z).sub (by omega) (by unfold Trial.reach;omega)

theorem original (fin : F.Final)
    (later : Late F (P++(cutSeal Q).1) (erase v) (headAt P) (headAt Z))
    (pos : i+headAt Z=i'+headAt P)
    (lo : middle K word window≤i) (hi : i≤middle K word window+Trial.reach g)
    (site : (F.line (erase v)).site i') : Broad F (P++Q) i i := by
  have early := e.margin base
  have prior : (F.line (P++(cutSeal Q).1)).site i := by
    rw [later.site pos (by omega)]
    exact site
  unfold middle at lo
  unfold middle Trial.reach at hi
  have past := (e.past base).shorter (show i≤K.coord word window+20*g.G by omega)
  have live := F.same_site later.old e.wf past.symm prior
  have length := e.ruler.2
  refine ⟨e.wf,fin.available e.wf past.lengths.1 live,live,by unfold Trial.reach;omega,
    Nat.le_refl _,by unfold Trial.reach;omega,?_,
    e.power.sub (by unfold Trial.reach;omega) (by omega),
    e.power.sub (by omega) (by unfold Trial.reach;omega)⟩
  intro a k left right
  unfold Trial.reach at left right
  exact e.quiet k (by omega) (by omega)

theorem baseAt (lo : middle K word window≤i) (hi : i≤middle K word window+Trial.reach g) :
    Base L P Q i := by
  have := base.early
  refine ⟨base.left,base.right,by omega,base.first,?_⟩
  intro a k left right
  unfold middle Trial.reach at hi
  exact e.span base k left (by omega)

end MainWindow
end
end GSH.Relocation

