module

public import GSH.Mixed.ActualSpan

@[expose] public section

set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Geom.Tape Avoider GSH.Recall
open scoped Classical
noncomputable section
variable {α β M D V : Type} {d L : Nat} {g : RawScale} {s : GSH.Sites.Scale}



namespace Journal
variable {π : Journal α M D d} {P : Line} {i j r s : Nat}

theorem route_earlier (live : i<P.bound) : (route P π).next i≤P.next i := by
  have k : (route P π).force i≤P.force i := by
    by_cases e : P.force i<P.bound
    · have h : min (i+1) P.bound≤P.force i := (search _ _ _).lower
      exact (search _ _ _).least _ (by omega) e
        ((post P _).mpr (.inl ((search _ _ _).yes e)))
    exact Nat.le_trans (search _ _ _).upper (Nat.le_of_not_gt e)
  rw [Line.next,Line.next,ite_eq_left live,ite_eq_left (show i<(route P π).bound from live)]
  change min (P.ordinary i) _≤min (P.ordinary i) _
  omega

theorem route_same (live : i<P.bound) (later : ¬Paid π ((route P π).next i)) :
    (route P π).next i=P.next i := by
  apply Nat.le_antisymm (route_earlier live)
  by_cases k : P.ordinary i≤(route P π).force i
  · have e : (route P π).next i=P.ordinary i := by
      rw [Line.next,ite_eq_left (show i<(route P π).bound from live)]
      exact Nat.min_eq_left k
    rw [e,Line.next,ite_eq_left live]
    exact Nat.min_le_left _ _

  have e : (route P π).next i=(route P π).force i := by
    rw [Line.next,ite_eq_left (show i<(route P π).bound from live)]
    exact Nat.min_eq_right (Nat.le_of_lt (Nat.lt_of_not_ge k))
  have old : i<(route P π).force i := by rw [←e];exact Line.next_adv _ _
  have hi : (route P π).force i<P.bound :=
    Nat.lt_of_lt_of_le (Nat.lt_of_not_ge k) (search _ _ _).upper
  rw [e] at later ⊢
  have w : P.post ((route P π).force i) :=
    ((post P _).mp ((search _ _ _).yes hi)).resolve_right (fun h => later h.2)
  exact P.must hi w _ old

def Turn (P : Line) (i : Nat) := P.chart.step (P.pick 0) i
def count (P : Line) := P.closing (P.pick 0)

theorem live : i<count P ↔ Turn P i<P.bound := by
  rw [count,Line.closing,← Nat.not_le,Line.earlier_le]
  exact Nat.not_le

theorem attend_iff : Attend P i ↔ ∃ r,r<count P ∧ Turn P r=i := by
  constructor
  · rintro ⟨a,r,b⟩
    exact ⟨r,live.mpr (by rw [show Turn P r=i from b];exact a),b⟩
  rintro ⟨r,l,rfl⟩
  exact ⟨live.mp l,r,rfl⟩

theorem on_site (e : i<count P) : P.site (Turn P i) :=
  Attend.alive (attend_iff.mpr ⟨i,e,rfl⟩) |>.2

theorem turn_block (e : i<count P) : block P (Turn P i)=i+1 :=
  P.visit (f:=P.pick 0) (i:=i) rfl (live.mp e)

def barrier (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | i+1 => if f (i+1) then i+1 else barrier f i

variable {f : Nat → Bool}

theorem barrier_le : barrier f i≤i := by
  induction i with
  | zero => exact Nat.le_refl _
  | succ i ih => rw [barrier];split <;> omega

theorem barrier_mark (m : f i) : barrier f i=i := by
  cases i with
  | zero => rfl
  | succ => rw [barrier,ite_eq_left m]

theorem barrier_next : barrier f i≤barrier f (i+1) := by
  have e := barrier_le (f:=f) (i:=i)
  rw [barrier];split <;> omega

end Journal
end
end GSH.Mixed.Cold

