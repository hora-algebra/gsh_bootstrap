module

public import GSH.Mixed.DeskReads

@[expose] public section

/-!
Simultaneous local readout on a common prefix. A successful
local award at the first active time is the global payment.
This holds even when the possible hit is a general target.
-/
set_option autoImplicit false
namespace GSH.Mixed.Hot.Desk
open GSH.Pay GSH.Avoider GSH.Mixed.Cold
open scoped Classical
noncomputable section

variable {α M V D P U I K J Q : Type} {d : Nat}
variable {F : Rules α M D P U I K V d} (B : Desk F Q J)

def Clear (m : Seat α M D P U K d) (t : Nat) :=
  ∀ i, i≤t → B.focus m i=none

variable {s : State α M D P U d} {a : GSH.Pay.Tape K} {i : I} {v : GSH.Pay.Answer K U}
variable {B} {n x : Nat}

theorem index (yes : B.focus ⟨s,a⟩ n=some (i,v)) :
    (F.page s).pos i=n := by
  obtain ⟨⟨_,legal,eq⟩,_,_⟩ := (F.board s).local_iff.mp yes
  change (F.board s).E.hits i=B.time s n at eq
  rw [B.address legal] at eq
  rcases Nat.lt_trichotomy ((F.page s).pos i) n with less|same|more
  · have := B.order s _ _ less; omega
  · exact same
  have := B.order s _ _ more; omega

theorem begin (B : Desk F Q J) (m : Seat α M D P U K d) : B.Clear m 0 := by
  obtain ⟨s,a⟩ := m
  intro n eq
  cases h : B.focus ⟨s,a⟩ n with
  | none => rfl
  | some t =>
    obtain ⟨i,v⟩ := t
    have here := index h
    have early := F.pos ((F.board s).local_iff.mp h).1.2.1
    omega

theorem Clear.more (h : B.Clear ⟨s,a⟩ n) (miss : B.focus ⟨s,a⟩ (n+1)=none) :
    B.Clear ⟨s,a⟩ (n+1) := by
  intro i le
  rcases Nat.lt_or_eq_of_le le with b|rfl
  · exact h i (by omega)
  exact miss

theorem Clear.winner (h : B.Clear ⟨s,a⟩ n) (hit : B.focus ⟨s,a⟩ (n+1)=some (i,v)) :
    F.localChoice s a=some (i,v) := by
  cases first : F.localChoice s a with
  | none => rw [B.miss first] at hit; contradiction
  | some t =>
    obtain ⟨j,u⟩ := t
    have now := B.hit first
    by_cases before : (F.page s).pos j ≤ n
    · rw [h _ before] at now; contradiction
    by_cases after : n+1 < (F.page s).pos j
    · rw [B.earlier first after] at hit; contradiction
    rw [show (F.page s).pos j=n+1 by omega] at now
    exact now.symm.trans hit

theorem after_current {x y : Geom.Tape α M D d}
    (e : s.front.bare=x++y) (win : F.localChoice s a=some (i,v))
    (whenAt : (F.page s).pos i=x.length) :
    Wire.bare (F.frontCut s i)=x ∧ F.beforeStop s i=y := by
  have t := F.between win
  have len : (Wire.bare (F.frontCut s i)).length=x.length := (span win).trans whenAt
  exact List.append_inj (t.symm.trans e) len

end
end GSH.Mixed.Hot.Desk
