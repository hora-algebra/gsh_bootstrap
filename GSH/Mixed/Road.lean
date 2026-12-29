module

public import GSH.Mixed.Entries
public import GSH.Mixed.Geom.RoleRank

@[expose] public section

/-! Corresponding suffixes of occupied time lines need only agree
strictly beyond a common arrival for payment tags. Counts then
differ by a constant and ages are literally the same. -/
set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Geom.Tape Avoider GSH.Recall PacketSpec
open scoped Classical
noncomputable section
variable {α M V D : Type} {d g δ r i j k q m n N : Nat}
    {P Q : Line} {p : Param}
    {w v : Journal α M D d}


variable {r' i' j' q' : Nat}


structure Road (P Q : Line) (r r' : Nat) : Prop where
  left : r≤P.bound
  right : r'≤Q.bound
  suffix : P.suffix r=Q.suffix r'

structure Routes (P Q : Line) (r r' : Nat) : Prop where
  left : Attend P r
  right : Attend Q r'
  same : (P.suffix r).Common (Q.suffix r') 0

namespace Routes
variable (h : Routes P Q r r')
include h

theorem symm : Routes Q P r' r :=
  ⟨h.right,h.left,h.same.symmetric⟩

theorem stops : P.bound+r'=Q.bound+r := by
  have stop := h.same.stop
  have := h.left.1
  have := h.right.1
  change P.bound-r=Q.bound-r' at stop
  omega

theorem steps (i n : Nat) :
    P.chart.step (r+i) n+r'=Q.chart.step (r'+i) n+r := by
  rw [Line.step_suffix (Nat.le_of_lt h.left.1),Line.step_suffix (Nat.le_of_lt h.right.1),
    h.same.orbit (Nat.zero_le _)]
  omega

theorem step (n : Nat) : P.chart.step r n+r'=Q.chart.step r' n+r := by
  simpa using h.steps 0 n

theorem blockAt (i : Nat) : P.label r (r+i)=Q.label r' (r'+i) := by
  have := h.stops
  apply Nat.le_antisymm
  · have lim := h.step (Q.label r' (r'+i))
    have bound := Q.earlier_def r' (min (r'+i+1) Q.bound)
    rw [Line.label] at lim
    apply P.label_le.mpr
    rw [Line.label]
    omega
  have lim := h.step (P.label r (r+i))
  have bound := P.earlier_def r (min (r+i+1) P.bound)
  rw [Line.label] at lim
  apply Q.label_le.mpr
  rw [Line.label]
  omega

theorem count (i : Nat) :
    block P (r+i) + block Q r' = block Q (r'+i) + block P r := by
  have A := Line.Through.blocks (Or.inl h.left.2 : P.Through _ r)
    h.left.1 (Nat.le_add_right r i)
  have B := Line.Through.blocks (Or.inl h.right.2 : Q.Through _ r')
    h.right.1 (Nat.le_add_right r' i)
  rw [h.blockAt i] at A
  unfold block
  omega

theorem offset (i j : Nat) :
    block P (r+i) + block Q (r'+j) = block Q (r'+i) + block P (r+j) := by
  have := h.count i
  have := h.count j
  omega

theorem move {i i' : Nat} (l : r≤i) (e : i+r'=i'+r)
    (a : Attend P i) : Attend Q i' := by
  obtain ⟨b,k,u⟩ := Orbit.suffix h.left a l
  have := h.stops
  have := h.step k
  exact Orbit.add h.right ⟨by omega,k,by omega⟩

theorem attend (i : Nat) :
    Attend P (r+i) ↔ Attend Q (r'+i) :=
  ⟨h.move (by omega) (by omega),h.symm.move (by omega) (by omega)⟩

theorem elapsedAt (i j : Nat) :
    elapsed P (r+i) (r+j)=elapsed Q (r'+i) (r'+j) := by
  have := h.offset i j
  unfold elapsed
  rw [propext (h.attend j)]
  split <;> omega

end Routes

theorem Road.routes (h : Road P Q r r') (a : Attend (Journal.route P w) r)
    (b : Attend (Journal.route Q v) r')
    (paid : ∀ i, 0<i → (Journal.Paid w (r+i) ↔ Journal.Paid v (r'+i))) :
    Routes (Journal.route P w) (Journal.route Q v) r r' := by
  refine ⟨a,b,(congrArg Line.bound h.suffix : (P.suffix r).bound=(Q.suffix r').bound),
    fun i _ _ => congrArg (fun X => X.site i) h.suffix,?_,
    fun i _ => congrArg (fun X => X.theta i) h.suffix,(congrArg Line.delay h.suffix : (P.suffix r).delay=(Q.suffix r').delay)⟩
  intro i l _
  have sit : P.site (r+i)=Q.site (r'+i) := congrArg (fun X => X.site i) h.suffix
  have pos : P.post (r+i)=Q.post (r'+i) := congrArg (fun X => X.post i) h.suffix
  simp only [Line.suffix,Journal.route,sit,pos,propext (paid i l)]

end
end GSH.Mixed.Cold

