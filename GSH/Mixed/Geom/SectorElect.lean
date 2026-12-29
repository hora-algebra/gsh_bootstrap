module

public import GSH.Mixed.Geom.SectorLane

@[expose] public section

/-! High windows on the raw word. First cut at the hard ends, then
choose a pair in the actual episode for the requested catalog. -/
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

namespace HighRange
variable (h : HighRange E K s₀ Θ η budget extra)
include h

theorem elect (offer : (R.layout word).Offers (.high window))
    (text : t=K.project word T o) (wf : WellFormed L t) (fin : F.Final)
    (last : Boundary.AtLast F) (hv : Listed V) (res : Reserves J) :
    ∃ P Q, t=P++Q ∧ Origin L P ∧ Base L P Q (K.coord word window+10*g.G) ∧
    ∀ Z v, History L Z → erase v=Z++(cutSeal Q).1 → Entire J E v →
    ∀ (cat : Beacon.Catalog p) (history : Nat → Nat → Option Nat),
    ∃ (live : 0<count (F.changed v)) (i origin j q : Nat) (post : Option Nat),
      Chosen cat U (visits F v live history) (selection J E v s₀ Θ η)
        (terms J E v fin hv) s.δ E.times.near j q post ∧
      readyRight J E v live history q post ∧ q+extra<count (F.changed v) ∧
      InLane (F.actual t wf) K word o window origin i ∧ Base L P Q i ∧
      Link F t (P++(cutSeal Q).1) (erase v) (headAt P) (headAt Z)
        i ((visits F v live history).time j) budget budget := by
  have e : MainWindow F K word o window t :=
    ⟨offer,text,wf,h.size,h.small,h.width⟩
  have room := e.ruler.2
  obtain ⟨P,Q,past,first,base⟩ :=
    Base.find wf (show middle K word window≤headAt t by unfold middle;omega)
  subst past
  refine ⟨P,Q,rfl,first,base,?_⟩
  intro Z v hist tape whole cat history
  let c := middle K word window+headAt Z-headAt P
  have pos : middle K word window+headAt Z=c+headAt P := by
    have := base.early
    unfold c
    omega
  obtain ⟨late,power⟩ := e.renewed base tape pos
  obtain ⟨live,j,q,post,sel,right,far,lo,lt,hi⟩ :=
    h.visit fin hv res whole cat history late power
  have site := (visits F v live history).atSite j
    (Nat.le_trans (Nat.le_of_lt sel.selected.before) sel.live)
  obtain ⟨i,origin,lane,frame,link⟩ :=
    e.source base fin last hist h.room tape pos lo (Nat.lt_trans lt hi) site
  exact ⟨live,i,origin,j,q,post,sel,right,far,lane,frame,link⟩

end HighRange
end
end GSH.Relocation

