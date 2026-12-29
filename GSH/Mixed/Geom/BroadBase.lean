module

public import GSH.Mixed.Geom.BroadJoin

@[expose] public section

/-! The base is the empty start or the final seal preceding the source.
A quiet prefix up to the source is enough, with open endpoints. -/
set_option autoImplicit false
namespace GSH.Relocation
open GSH.Avoider GSH.Recall GSH.Mixed GSH.Mixed.Geom Geom.Tape GSH.Mixed.Cold
open scoped Classical
noncomputable section

variable {A M V Y : Type} {L : Nat} {g : RawScale} {T : Action A M V}
    {R : Raw A g} {s : GSH.Sites.Scale} {C : Code A M}
    {t u v w l r l' r' : Geom.Tape A M Y g.d} {a b i j k n m p₀ q z : Nat}
    {F : Almanac T R s C L Y} {f : Frame A M Y g.d}
    {i' j' k' q' n' m' fore aft : Nat}


open Incidence GSH.Mixed.PacketSpec
variable {p : Param} {U : GSH.Beacon.Tables p} {d b₀ : Nat} {Aux : Type}
  {D : GSH.Beacon.Ports U d}
  {H : Almanac T R s C L (Record D M V b₀ Aux)}
  {P Q Z W X : Incidence.Program A M V D b₀ Aux g.d}
  {a₀ c₀ : PortRef A M V D b₀ Aux g.d}


theorem reachPositive (g : RawScale) : 0<Trial.reach g := by
  have := g.big
  have := g.thick
  unfold Trial.reach
  omega

structure Base (L : Nat) (P Q : Incidence.Program A M V D b₀ Aux g.d) (i : Nat) : Prop where
  left : WellFormed L P
  right : WellFormed L Q
  early : headAt P≤i
  first : headAt P=0 ∨ ∃ a : PortRef A M V D b₀ Aux g.d,
    a.Known L (P++Q) ∧ a.output=headAt P ∧ a.kind.hard
  clear : SoftZone L (P++Q) (headAt P) i

namespace Base

theorem of_step (old : WellFormed L P) (new : WellFormed L Q)
    (early : headAt P≤i) (later : i≤headAt P+headAt (cutSeal Q).1)
    (first : headAt P=0 ∨ ∃ a : PortRef A M V D b₀ Aux g.d,
      a.Known L (P++Q) ∧ a.output=headAt P ∧ a.kind.hard) : Base L P Q i :=
  ⟨old,new,early,first,Joining.soft_prefix later⟩

variable (base : Base L P Q i) (broad : Broad H (P++Q) i j)
include base broad

theorem west : headAt P+Trial.reach g≤i := by
  have lo := broad.early
  rcases base.first with z|⟨a,k,e,d⟩
  · omega
  apply Nat.le_of_not_gt
  intro small
  have := base.early
  have := broad.order
  have no := broad.soft k (by omega) (by omega)
  simp [no] at d

theorem forward : SoftZone L (P++Q) (headAt P) (j+Trial.reach g) := by
  intro a yes lo hi
  by_cases h : a.output<i
  · exact base.clear yes lo h
  have := reachPositive g
  have := broad.early
  exact broad.soft yes (by omega) hi

theorem through : j+Trial.reach g≤headAt P+headAt (cutSeal Q).1 :=
  (base.forward broad).cut base.right H.length_pos broad.span

theorem nonempty : (cutSeal Q).1≠[] := by
  have low := base.west broad
  have high := base.through broad
  have order := broad.order
  intro eq
  rw [eq,show headAt ([] : Incidence.Program A M V D b₀ Aux g.d)=0 from rfl] at high
  have := reachPositive g
  omega

theorem protect : Protected R (P++Q) (P++(cutSeal Q).1) j (Trial.reach g) := by
  refine ⟨⟨_,(cutSeal Q).2,[],?_,(List.append_nil _).symm,?_⟩,broad.front⟩
  · rw [List.append_assoc,combined]
  change _≤headAt _
  rw [head_advance]
  exact base.through broad

theorem link (fin : H.Final) (left : inwardSpace s g C fore)
    (right : inwardSpace s g C aft)
    (past : Late H (P++(cutSeal Q).1) (Z++(cutSeal Q).1) (headAt P) (headAt Z))
    (place : i+headAt Z=i'+headAt P) :
    Link H (P++Q) (P++(cutSeal Q).1) (Z++(cutSeal Q).1)
      (headAt P) (headAt Z) i i' fore aft :=
  ⟨broad.valid,(base.protect broad).inward fin right broad.valid past.old broad.order,
    past,base.early,place,broad.costLeft left (base.west broad)⟩

end Base
end
end GSH.Relocation

