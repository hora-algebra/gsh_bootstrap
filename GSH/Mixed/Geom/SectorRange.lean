module

public import GSH.Mixed.Geom.SectorCost
public import GSH.Mixed.Geom.FramePanel
public import GSH.Mixed.Geom.RestartSuffix
public import GSH.Mixed.RealChoice

@[expose] public section

/-! Uniform numerical hypotheses for a high window. The history,
prior raw words, and the location of the window may vary. -/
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

def visitsNeeded (p : Param) (near terminal extra : Nat) :=
  sweep p near+terminal+extra+5

def windowNeeded (p : Param) (near terminal extra : Nat) :=
  highWindow p.L.H (visitsNeeded p near terminal extra)

structure HighRange (E : Ledger F) (K : Geom.Control R) (s₀ : GSH.Control.Scales)
    (Θ η budget extra : Nat) : Prop where
  bounds : Bounds p s₀ Θ η
  pace : 4*(E.times.near+23)≤E.radius
  timing : Opportunity.width E.times.near≤s₀.K
  long : 100*s₀.K≤10*p.L.H
  size : L≤80*g.base
  small : seamMargin K≤s.R
  width : s.δ≤K.pre
  room : inwardSpace s g C budget
  scan : inwardSpace s g C (windowNeeded p E.times.near E.times.terminal extra)

end
end GSH.Relocation

