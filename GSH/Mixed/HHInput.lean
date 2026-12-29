module

public import GSH.Mixed.HHReach
public import GSH.Mixed.Geom.HorizonMove
public import GSH.Mixed.WatchFree
public import GSH.Mixed.OfferedSeat
public import GSH.PortInk.Reading

@[expose] public section

/-!
The chronological assertion needed on the agreement alternative.
The two scripts are allowed to have entirely different histories.
No location in the older script, other than the held gap, is
compared by an equality of positions. The retained product on the
first step, and the following ones, is part of the high disclosure.
-/
set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Geom.Tape Avoider GSH.Recall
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

variable {a c z : PortRef α M V D₀ b Aux g.d}


variable {q' r' j' i' : Nat} {δ : Int}
    {a' c' z' : PortRef α M V D₀ b Aux g.d}
    {m₀ m₁ : Message p}

variable {l l' : Nat}

variable {lamp : GSH.Orbit.Lamp α} {Z : D₀.E.Coarse lamp.k}
    {σ : Echo U}

variable {x' y' : Incidence.Program α M V D₀ b Aux g.d}
    {z₁ z₂ : V} {Θ : Nat} {k' a₀ c₀ : Nat}

/-- One agreed high visit. -/
structure StableHigh (J : Dispatching F) (E : Ledger F)
    (t t' : Incidence.Program α M V D₀ b Aux g.d) (i i' j j' : Nat) : Prop where
  high : GSH.Rejoin.Retains F J.S J.B t t' i i' j j'
  signs : RowsAt U ((j':Int)-j) (E.voice.row t i) (E.voice.row t' i') ∧
    ColumnsAt U ((j':Int)-j) (E.voice.column t i) (E.voice.column t' i')

/-- A literal seam plus the high steps leading into it.
The two current addresses differ by only a known residue.
All addresses from their next visits onwards differ by
the fixed displacement. -/
structure HHSeam (J : Dispatching F) (E : Ledger F)
    (w v : Journal α M (Record D₀ M V b Aux) g.d)
    (q q' j j' l l' r r' : Nat) : Prop where
  horizon : Horizon E w v q q' j j' l l' r r'
  suffix : GSH.Boundary.Suffix F (erase w) (erase v) j j'
  distant : j+s.δ+200*s.R≤(F.changed w).next q
  anchor : F.okHigh J.S J.B (erase w) q → j+s.δ+200*s.R≤F.firstAt J.S J.B (erase w) q
  first : StableHigh J E (erase w) (erase v) q q' j j'
  following : ∀ i i', (F.changed w).next q≤i → i<r → i+j'=i'+j →
    Attend (F.changed w) i → StableHigh J E (erase w) (erase v) i i' j j'

namespace Dossier

/-- Numerical and stability assumptions shared by both sides. -/
structure HHSetup (J : Dispatching F) (E : Ledger F) (Θ : Nat) : Prop where
  op : Operating J E
  fin : F.Final
  hv : Listed V
  radius : 4*(E.times.near+23)≤E.radius
  buffer : p.hist+12000≤Θ
  safe : Θ≤p.L.k

/-- Held position in an ordinary chronological calculation. -/
structure HHInput (J : Dispatching F) (E : Ledger F) (Θ : Nat)
    (S : RegisterState α M V D₀ b Aux g.d)
    (x t : Incidence.Program α M V D₀ b Aux g.d) (q : Nat) : Prop where
  arrived : Arrived J E S (x++t)
  cut : Canonical x
  position : S.first+headAt x=q
  noPay : S.Quiet J E (x++t) (x.length+1)
  safe : S.FreeWindow J E (x++t) q Θ
  margin : block (F.changed (S.script (x++t))) q + E.times.terminal + 2*E.radius + 12000 <
    block (F.changed (S.script (x++t))) (headAt (S.script (x++t)))

def CanRejoin (J : Dispatching F) (E : Ledger F) (Θ : Nat) :=
  ∀ ⦃S x t q S' x' t' q' j j' l l' r r' z z'⦄,
    HHInput J E Θ S x t q → HHInput J E Θ S' x' t' q' →
    HHSeam J E (S.script (x++t)) (S'.script (x'++t')) q q' j j' l l' r r' →
    Ink.physical J E (S.script (x++t)) S.first q S.start S.cache z =
      Ink.physical J E (S'.script (x'++t')) S'.first q' S'.start S'.cache z' →
    S.resume J E x t z=S'.resume J E x' t' z'


end Dossier
end
end GSH.Mixed.Cold

