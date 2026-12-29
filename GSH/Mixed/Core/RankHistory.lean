module

public import GSH.Mixed.Core.PastCosts

@[expose] public section

/-!
Absolute clocks can change behind a handover. Ordinals in the
recent aperture transfer unchanged. A genuine list also satisfies
the replacement tests on the other line. No prepayment approval
of copied owners or actual earlier irreversible history is needed.
-/
set_option autoImplicit false
namespace GSH.Recall
variable {A B : Line} {δ g s x y z q w n i j t : Nat}

structure Room (A : Line) (δ w s q : Nat) : Prop where
  live : q<A.bound
  wide : A.clock δ (A.theta s)+budget δ w < A.clock δ q

theorem general_room (m : A.Measured δ g) {name : Line.Name}
    (named : A.Names δ x q name) (valid : A.site x) (ordered : s ≤ x)
    (count : 40*(w+10) ≤ name.count) : Room A δ w s q := by
  have start := A.ending (δ:=δ) s _ (m.front s)
  have o := A.ordered δ ordered
  have room := m.interval_low valid named.reference_live
  have := named.minCost
  have size := Nat.mul_le_mul_right δ count
  rw [Nat.mul_assoc 40] at size
  have := m.pos
  exact ⟨named.alive,by unfold budget; omega⟩

theorem aged_room (m : A.Measured δ g) (valid : A.site x) (ordered : s ≤ x)
    (real : q<A.bound) (time : A.chart.step x n=q)
    (count : 40*(w+10)+1 ≤ n) : Room A δ w s q := by
  have start := A.ending (δ:=δ) s _ (m.front s)
  have o := A.ordered δ ordered
  have room := m.interval_low (n:=n) valid (by rwa [time])
  rw [time] at room
  have size := Nat.mul_le_mul_right δ count
  rw [Nat.add_mul,Nat.mul_assoc 40] at size
  have := m.pos
  exact ⟨real,by unfold budget; omega⟩

namespace Room
variable (wide : Room A δ w s q) (common : A.Common B s)
include wide

theorem later : A.theta s < q := by
  have := wide.wide
  apply Nat.lt_of_not_le
  intro order
  have := A.ordered δ order
  omega

theorem after (near : threshold A δ w q ≤ A.clock δ y) : A.theta s < y := by
  have := wide.wide
  unfold threshold at near
  apply Nat.lt_of_not_le
  intro o
  have := A.ordered δ o
  omega

include common

theorem next : Room B δ w s q := by
  have := common.later_clock (δ:=δ) (Nat.le_refl _) (Nat.le_of_lt wide.later)
  have := wide.wide
  refine ⟨by rw [← common.stop]; exact wide.live,?_⟩
  rw [←common.threshold s (Nat.le_refl _)]
  omega

theorem age (near : threshold A δ w q ≤ A.clock δ y) :
    threshold B δ w q ≤ B.clock δ y := by
  have a := common.later_clock (δ:=δ) (Nat.le_refl _) (Nat.le_of_lt wide.later)
  have b := common.later_clock (δ:=δ) (Nat.le_refl _) (Nat.le_of_lt (wide.after near))
  unfold threshold at *
  omega

theorem ordinal (m : A.Measured δ g) (m' : B.Measured δ g) (order : y ≤ q) :
    ordinalAt A δ w q y=ordinalAt B δ w q y := by
  let u := A.clock δ q-budget δ w-A.clock δ (A.theta s)
  have high := wide.wide
  have pos : 0<u := by unfold u; omega
  have same := common.later_clock (δ:=δ) (Nat.le_refl _) (Nat.le_of_lt wide.later)
  have l : threshold A δ w q=A.clock δ (A.theta s)+u := by unfold threshold u; omega
  have r : threshold B δ w q=B.clock δ (A.theta s)+u := by unfold threshold u; omega
  have now := Nat.lt_trans wide.later wide.live
  have here := Nat.le_trans order (Nat.le_of_lt wide.live)
  unfold ordinalAt
  rw [l,r,common.inside_rank m m' (Nat.le_refl _) now (Or.inl pos) here]

theorem exact (m : A.Measured δ g) (m' : B.Measured δ g)
    (active : A.site y) (near : threshold A δ w q ≤ A.clock δ y) (past : y ≤ q)
    (other : B.site z) (inside : threshold B δ w q ≤ B.clock δ z)
    (same : ordinalAt A δ w q y=ordinalAt B δ w q z) : y=z := by
  have a := wide.after near
  have inter := common.tail y (Nat.le_of_lt a) (Nat.lt_of_le_of_lt past wide.live)
  rw [wide.ordinal common m m' past] at same
  exact B.rank_unique δ (inter.symm.trans active) other (wide.age common near) inside
    (Nat.succ.inj same)
end Room

abbrev Row := Nat → Option Nat
def slip (A : Line) (row : Row) (i : Nat) : Prop :=
  ∃ y x, row (i+1)=some y ∧ row i=some x ∧ x<A.next y

structure LegalRow (A : Line) (δ w q : Nat) (row : Row) : Prop where
  head : row 0=some q
  sites : ∀ i, i ≤ w → ∀ y, row i=some y →
    y ≤ q ∧ A.site y ∧ threshold A δ w q ≤ A.clock δ y
  edge : ∀ i, i<w → ∀ y, row (i+1)=some y →
    ∃ x, row i=some x ∧ y<x ∧ x ≤ A.next y
  unique : ∀ i j, i<j → j<w → slip A row i → slip A row j → False

def encode (A : Line) (δ w q : Nat) (row : Row) := fun i =>
  if i ≤ w then (row i).map (ordinalAt A δ w q) else none

namespace Path.Operative
variable {P : Path A}
theorem row (op : P.Operative w t) (m : A.Measured δ g) (live : t ≤ P.last) :
    LegalRow A δ w (P.time t) (P.recent t) :=
  ⟨P.newest t live,fun _ a _ e =>
    ⟨op.order live a e,(op.sites _ a _ e).2,op.inBudget m live a e⟩,op.edge,op.only⟩
end Path.Operative

namespace LegalRow
variable {r l : Row} (real : LegalRow A δ w q r) (wide : Room A δ w s q)
    (common : A.Common B s)
include real wide common

theorem successor (age : i ≤ w) (cell : r i=some y) : A.next y=B.next y := by
  have := wide.after (real.sites _ age _ cell).2.2
  have := A.ahead s
  exact common.successor (by omega)

theorem shorter (age : i<w) (over : slip B r i) : slip A r i := by
  obtain ⟨a,b,old,young,smaller⟩ := over
  exact ⟨a,b,old,young,by rw [real.successor wide common age old]; exact smaller⟩

theorem transfer : LegalRow B δ w q r := by
  refine ⟨real.head,?_,?_,?_⟩
  · intro i age y cell
    obtain ⟨past,site,near⟩ := real.sites _ age _ cell
    have edge := common.tail y (Nat.le_of_lt (wide.after near)) (Nat.lt_of_le_of_lt past wide.live)
    exact ⟨past,edge.symm.trans site,wide.age common near⟩
  · intro i age y cell
    rw [←real.successor wide common age cell]
    exact real.edge i age y cell
  · intro i j lt ok a b
    exact real.unique i j lt ok (real.shorter wide common (by omega) a)
      (real.shorter wide common ok b)

theorem report (m : A.Measured δ g) (m' : B.Measured δ g) :
    encode A δ w q r=encode B δ w q r := by
  funext i
  unfold encode
  by_cases age : i ≤ w
  · rw [ite_eq_left age, ite_eq_left age]
    cases h : r i with
    | none => rfl
    | some y =>
      have e := wide.ordinal common m m' (real.sites _ age _ h).1
      simp [e]
  · rw [ite_eq_right age,ite_eq_right age]

theorem recover (m : A.Measured δ g) (m' : B.Measured δ g)
    (offer : LegalRow B δ w q l) (same : encode A δ w q r=encode B δ w q l)
    (age : i ≤ w) : r i=l i := by
  have c := congrFun same i
  simp only [encode,ite_eq_left age] at c
  cases p : r i <;> cases u : l i <;> simp [p,u] at c ⊢
  have a := real.sites _ age _ p
  have b := offer.sites _ age _ u
  exact wide.exact common m m' a.2.1 a.2.2 a.1 b.2.1 b.2.2 c

end LegalRow
end GSH.Recall
