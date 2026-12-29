module

public import GSH.Mixed.LateRoad
public import GSH.Mixed.Names

@[expose] public section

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


variable {P Q : Line} {A₀ : Aim} {δ₀ : Nat}

theorem current_fewer (e : headAt w≤i) :
    (route P (attach w t)).Fewer i k j ↔ P.Fewer i k j := by
  simp only [Line.Fewer,attach,continue_on _ _ _ e]
  rfl

theorem current_goal (e : headAt w≤i) (u : GSH.Pay.Goal) :
    u.points (route P (attach w t)) δ₀ i False j ↔ u.points P δ₀ i False j := by
  cases u with
  | terminal => rfl
  | orbit n =>
    simp only [Pay.Goal.points,attach,continue_on _ _ _ e]
    rfl
  | general n m => exact and_congr Iff.rfl (current_name e)

theorem current_moves (e : headAt w≤i) :
    A₀.Moves (route P (attach w t)) δ₀ i j ↔ A₀.Moves P δ₀ i j := by
  simp only [Aim.Moves,Aim.left,current_goal e,current_fewer e]
  rfl

theorem current_close (e : headAt w≤i) :
    A₀.Closes (route P (attach w t)) i ↔ A₀.Closes P i := by
  simp only [Aim.Closes,Aim.left,current_fewer e]
  rfl

namespace Road
variable (h : Road P Q r r')
include h

theorem live (i : Nat) : Alive P (r+i) ↔ Alive Q (r'+i) := by
  have := Line.bound_suffix h.left
  rw [h.suffix] at this
  have := Line.bound_suffix h.right
  exact and_congr (by omega) (iff_of_eq (congrArg (fun X : Line => X.site i=true) h.suffix))

theorem fewer (i n j : Nat) :
    P.Fewer (r+i) n (r+j) ↔ Q.Fewer (r'+i) n (r'+j) := by
  rw [Line.fewer_suffix h.left,h.suffix,←Line.fewer_suffix h.right]

theorem names (a : P.Measured δ₀ k) (b : Q.Measured δ₀ k) (i j : Nat)
    (u : GSH.Pay.Goal) :
    u.points P δ₀ (r+i) False (r+j) ↔ u.points Q δ₀ (r'+i) False (r'+j) := by
  have site : P.site (r+i)=Q.site (r'+i) :=
    congrArg (fun X => X.site i) h.suffix
  cases u with
  | terminal => simp [Pay.Goal.points]
  | orbit n =>
    have := Line.bound_suffix h.left
    rw [h.suffix] at this
    have := Line.bound_suffix h.right
    rw [Pay.Goal.points,Pay.Goal.points,site,Line.step_suffix h.left,Line.step_suffix h.right,
      h.suffix]
    exact and_congr (by omega) (and_congr Iff.rfl (by omega))
  | general n m =>
    rw [Pay.Goal.points,Pay.Goal.points,site,Line.names_suffix h.left a,
      Line.names_suffix h.right b,h.suffix]

theorem moves (a : P.Measured δ₀ k) (b : Q.Measured δ₀ k)
    (i j : Nat) (m : Aim) : m.Moves P δ₀ (r+i) (r+j) ↔ m.Moves Q δ₀ (r'+i) (r'+j) := by
  simp only [Aim.Moves,Aim.left,h.live,h.fewer,h.names a b,Nat.add_lt_add_iff_left]

theorem closes (i : Nat) (m : Aim) : m.Closes P (r+i) ↔ m.Closes Q (r'+i) := by
  simp only [Aim.Closes,h.live,Aim.left]
  have z := Line.bound_suffix h.left
  rw [h.suffix] at z
  rw [z,Line.bound_suffix h.right]
  simp only [h.fewer]

end Road
end
end GSH.Mixed.Cold

