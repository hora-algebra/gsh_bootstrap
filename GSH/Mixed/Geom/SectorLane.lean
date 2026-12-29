module

public import GSH.Mixed.Geom.SectorBack

@[expose] public section

/-! Each actual site chosen in this interval determines a literal
raw departure, with both cost margins after relocation. -/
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

theorem source (fin : F.Final) (last : Boundary.AtLast F) (hist : History L Z)
    (room : inwardSpace s g C budget)
    (text : erase v=Z++(cutSeal Q).1)
    (pos : middle K word window+headAt Z=c+headAt P)
    (lo : c<i') (hi : i'<c+Trial.reach g)
    (site : (F.line (erase v)).site i') :
    ∃ i origin, InLane (F.actual (P++Q) e.wf) K word o window origin i ∧ Base L P Q i ∧
      Link F (P++Q) (P++(cutSeal Q).1) (erase v) (headAt P) (headAt Z)
        i i' budget budget := by
  let i := middle K word window+(i'-c)
  have place : i+headAt Z=i'+headAt P := by unfold i;omega
  have before : middle K word window≤i := Nat.le_add_right ..
  have after : i≤middle K word window+Trial.reach g := by unfold i;omega
  have later := e.shift base fin last hist
  have moved : Late F (P++(cutSeal Q).1) (erase v) (headAt P) (headAt Z) := by
    rw [text]
    exact later
  have broad := e.original base fin moved place before after site
  have frame := e.baseAt base before after
  obtain ⟨origin,lane⟩ := InLane.from_band (A:=F.actual (P++Q) e.wf)
    e.offer e.text e.size e.small e.width broad.site broad.live
    (by unfold middle at before;omega) (by unfold middle Trial.reach at after;omega)
  refine ⟨i,origin,lane,frame,?_⟩
  rw [text]
  exact frame.link broad fin room room later place

end MainWindow
end
end GSH.Relocation

