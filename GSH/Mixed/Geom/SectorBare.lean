module

public import GSH.Mixed.Geom.SectorVisit

@[expose] public section

/-! A literal high region has a straight quiet central part. The
proof uses only the original projection and the barrier condition. -/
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

def middle (K : Geom.Control R) (word : Word α) (window : Nat) :=
  K.coord word window+10*g.G

structure MainWindow (F : Almanac T R s C L (Record D₀ M V b Aux))
    (K : Geom.Control R) (word : Word α)
    (o : Geom.Run α → Geom.Prior → Record D₀ M V b Aux)
    (window : Nat) (t : Incidence.Program α M V D₀ b Aux g.d) : Prop where
  offer : (R.layout word).Offers (.high window)
  text : t=K.project word T o
  wf : WellFormed L t
  size : L≤80*g.base
  small : seamMargin K≤s.R
  width : s.δ≤K.pre

namespace MainWindow
variable (e : MainWindow F K word o window t)
include e

theorem ruler :
    K.coord word (window+20*g.G)=K.coord word window+20*g.G ∧
    K.coord word window+20*g.G≤headAt t := by
  have p := ((high_corridor e.offer).straight e.text).fix
    (window+20*g.G) (Nat.le_add_right ..) (Nat.le_refl _)
  have m := (K.coord_mono word e.offer.1).1
  rw [Control.coord_last e.text] at m
  omega

theorem power :
    PowerBound R t (K.coord word window) (K.coord word window+20*g.G) := by
  rw [←e.ruler.1]
  exact ((high_corridor e.offer).straight e.text).powerBound e.text (Trial.high_bare e.offer)

theorem quiet : SoftZone L t (K.coord word window) (K.coord word window+20*g.G) := by
  intro a known after before
  obtain ⟨z,wit,_,rfl⟩ := Panel.at_ref e.text e.size F.length_pos known
  rw [z.ref_positions.2,←wit.coords.2.2] at after before
  rw [z.ref_kind,z.bits.1]
  rw [←e.ruler.1] at before
  apply (high_corridor e.offer).soft z.ok.run
  · apply Nat.lt_of_not_ge
    intro bad
    have claim : window+20*g.G≤z.date := by
      have := z.ok.run.offset
      have := z.ok.early
      have := z.enter
      unfold Panel.first at this
      unfold Panel.date
      omega
    exact Nat.not_le_of_gt before (K.coord_mono word claim).1
  apply Nat.lt_of_not_ge
  intro bad
  have claim : z.date≤window :=
    Nat.le_trans z.ok.early.2.2.2 (Nat.le_trans z.ok.inner.1 bad)
  exact Nat.not_le_of_gt after (K.coord_mono word claim).1

end MainWindow
end
end GSH.Relocation

