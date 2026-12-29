module

public import GSH.Mixed.Rival

@[expose] public section

/-!
At a common proper prefix a seal cannot be visible on just
one of the possible words. A bare end has no correction in an
unpaid episode. Thus the numerical steps being compared are
ordinary unless the inspected segments are identical.
-/
set_option autoImplicit false
namespace GSH.Mixed.Hot
open GSH.Pay GSH.Avoider GSH.Mixed.Cold
open scoped Classical
noncomputable section

variable {α M V D P U I K J Q : Type} {d : Nat}
variable {s t : State α M D P U d}
variable {x y z : Geom.Tape α M D d}

namespace State

theorem completes (s : State α M D P U d) :
    Geom.Tape.cutSeal s.front.bare=(s.front.bare,[]) := by
  by_cases e : Geom.Tape.seals s.unread=0
  · exact Geom.Tape.noSeal (by rw [Wire.bare_seals,(all e).1,e])
  have h : Geom.Tape.Through s.front := Geom.Tape.through (Nat.pos_of_ne_zero e)
  have u := h.split []
  rw [List.append_nil] at u
  rw [Wire.cut,u]
  rfl

theorem unsealed (e : s.front.bare=x++y) (f : t.front.bare=x++z) (distinct : y≠z)
    (last : y=[]) : Geom.Tape.seals s.unread=0 := by
  subst y
  rw [List.append_nil] at e
  by_cases empty : Geom.Tape.seals s.unread=0
  · exact empty
  have h : Geom.Tape.Through s.front := Geom.Tape.through (Nat.pos_of_ne_zero empty)
  have b : Geom.Tape.Through s.front.bare := by
    obtain ⟨u,i,k,v,a,d,ready⟩ := h
    exact ⟨Wire.bare u,i,k,v.1,by rw [a,Wire.bare_append]; rfl,by simpa,ready⟩
  have full := t.completes
  rw [e] at b
  rw [f,b.split] at full
  exact (distinct (Prod.mk.inj full).2.symm).elim

end State

variable {F : Rules α M D P U I K V d} {B : Desk F Q J}
variable {a : GSH.Pay.Tape K} {i : I} {v : GSH.Pay.Answer K U}

theorem Desk.shared_open (e : s.front.bare=x++y)
    (f : t.front.bare=x++z) (distinct : y≠z)
    (yes : B.focus ⟨s,a⟩ x.length=some (i,v)) :
    ¬ (F.page s).ends i := by
  intro term
  have h := index yes
  obtain ⟨r,hc⟩ := F.ends ((F.board s).local_iff.mp yes).1.2.1 term
  have a := congrArg List.length e
  rw [Wire.bare_length,List.length_append] at a
  have b : y=[] := List.eq_nil_of_length_eq_zero (by omega)
  exact (Nat.ne_of_gt hc) (State.unsealed e f distinct b)

theorem Desk.silent (T : Action α M V) (e : s.front.bare=x++y)
    (f : t.front.bare=x++z) (distinct : y≠z)
    (bare : Geom.Tape.seals s.unread=0 → (F.page s).closing=T.zero)
    (no : B.focus ⟨s,a⟩ x.length=none) :
    (B.site T ⟨s,a⟩ x.length (decide (y=[]))).fresh=none ∧
    (B.site T ⟨s,a⟩ x.length (decide (y=[]))).charge=T.zero := by
  rw [Desk.site,no]
  by_cases endHere : y=[]
  · simp [Desk.event,endHere,bare (State.unsealed e f distinct endHere)]
  · simp [Desk.event,endHere]

end
end GSH.Mixed.Hot
