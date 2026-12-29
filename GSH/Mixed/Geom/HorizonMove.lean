module

public import GSH.Mixed.Geom.HorizonStep
public import GSH.Boundary.Right

@[expose] public section

/-! Translate an aim across two high histories. The target visit or
the reference of a general target must be strictly after the seam. -/
set_option autoImplicit false
namespace GSH.Mixed.Cold
open GSH.Recall
open scoped Classical
noncomputable section
variable {P Q : Line} {i j q q' k k' r r' m n δ a a' x x' : Nat}

namespace SharedVisits
variable (h : SharedVisits P Q q q' k k')
include h

theorem move {a : Aim} (pos : 0<δ)
    (sight : SiteAlignment P Q (P.next q) (Q.next q'))
    (fee : a.Moves P δ k x) (later : q<x)
    (after : ∀ n m, a.target=.general n m → q<P.chart.step k n) :
    ∃ x', a.Moves Q δ k' x' ∧ x+Q.next q'=x'+P.next q ∧
      P.next q≤x ∧ Q.next q'≤x' := by
  have claim := fee.2.2.1
  have ge : P.next q≤x := by
    cases e : a.target with
    | terminal => exact (fee.open e).elim
    | orbit n =>
      rw [e] at claim
      rw [←claim.2.2] at later ⊢
      exact (h.future later).1
    | general n m =>
      rw [e] at claim
      exact Nat.le_trans (h.future (after n m e)).1 (Nat.le_of_lt claim.2.before)
  let x' := Q.next q'+(x-P.next q)
  have eq : x+Q.next q'=x'+P.next q := by unfold x';omega
  have ge' : Q.next q'≤x' := Nat.le_add_right _ _
  have := Q.next_adv q'
  have := h.prior
  refine ⟨x',⟨by omega,h.right.alive,?_,fun n cap =>
    h.limit later (Nat.le_of_lt fee.site.1) eq (fee.2.2.2 _ cap)⟩,eq,ge,ge'⟩
  cases e : a.target with
  | terminal => exact (fee.open e).elim
  | orbit n =>
    rw [e] at claim
    have date := claim.2.2
    have := h.future (n:=n) (by omega)
    have := claim.1
    have := h.paths.stops
    exact ⟨by omega,h.right.alive.2,by omega⟩
  | general n m =>
    rw [e] at claim
    have z := h.future (after n m e)
    exact ⟨h.right.alive.2,sight.name pos z.1 z.2.2 eq claim.2⟩

end SharedVisits
end
end GSH.Mixed.Cold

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



namespace Horizon
variable (h : Horizon E w v q q' j j' l l' r r')
variable {k' : Nat} {a₀ : Aim}
include h

theorem sight (shared : Boundary.Suffix F (erase w) (erase v) j j')
    (late : j+s.δ+200*s.R≤(F.changed w).next q) :
    SiteAlignment (F.changed w) (F.changed v) ((F.changed w).next q) ((F.changed v).next q') := by
  refine ⟨Nat.le_of_lt h.roads.left.1,Nat.le_of_lt h.roads.right.1,h.roads.stops,?_⟩
  intro i
  have := h.root
  let n := (F.changed w).next q+i-j
  have old : (F.changed w).next q+i=j+n := by unfold n;omega
  have new : (F.changed v).next q'+i=j'+n := by unfold n;omega
  rw [old,new]
  exact shared.shield.site (i:=n) (by unfold n;omega)

theorem visits (old : Attend (F.changed w) k) (new : Attend (F.changed v) k')
    (x : k≤q) (y : k'≤q')
    (eq : block (F.changed w) q+block (F.changed v) k'=
      block (F.changed v) q'+block (F.changed w) k) :
    SharedVisits (F.changed w) (F.changed v) q q' k k' :=
  ⟨old,new,h.old.here,h.new.here,x,y,eq,h.roads⟩

theorem move
    (shared : SiteAlignment (F.changed w) (F.changed v) ((F.changed w).next q) ((F.changed v).next q'))
    (old : Attend (F.changed w) k) (new : Attend (F.changed v) k')
    (x : k≤q) (y : k'≤q')
    (eq : block (F.changed w) q+block (F.changed v) k'=
      block (F.changed v) q'+block (F.changed w) k)
    (fee : a₀.Moves (F.changed w) s.δ k i) (later : q<i)
    (after : ∀ n m, a₀.target=.general n m → q<(F.changed w).chart.step k n) :
    ∃ i', a₀.Moves (F.changed v) s.δ k' i' ∧ i+j'=i'+j ∧
      (F.changed w).next q≤i ∧ (F.changed v).next q'≤i' := by
  have pos := (F.measured _ h.old.ok).pos
  obtain ⟨i',m,d,lo,hi⟩ := (h.visits old new x y eq).move pos shared fee later after
  exact ⟨i',m,by have := h.root;omega,lo,hi⟩

theorem close (old : Attend (F.changed w) k) (new : Attend (F.changed v) k')
    (x : k≤q) (y : k'≤q')
    (eq : block (F.changed w) q+block (F.changed v) k'=
      block (F.changed v) q'+block (F.changed w) k)
    (fee : a₀.Closes (F.changed w) k) :
    a₀.Closes (F.changed v) k' :=
  (h.visits old new x y eq).close fee

end Horizon
end
end GSH.Mixed.Cold

