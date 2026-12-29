module

public import GSH.Mixed.Geom.Central

@[expose] public section

/-! A nonempty support ending exactly at the seam or starting
exactly there is treated as incident. The strict inequalities
here give the additional mismatching letter on its witnessed
side. A chain with unlike pad groups is entirely passive. -/
set_option autoImplicit false
namespace GSH.Mixed.Geom
open GSH.Avoider GSH.High GSH.Mix.Period
open scoped Classical
noncomputable section

variable {α M V D D' : Type} {L : Nat} {g : RawScale} {T : Action α M V}
  {R : Raw α g} {s : GSH.Sites.Scale} {C : Code α M}
  {A : Timeline T R s C L D} {K : Control R} {w : Word α}
  {t u v : Tape α M D g.d} {F : Run α} {p : Prior} {i j x z : Nat}

open Tape
variable {l m r : List (Run α)} {y : Run α → Prior → D}
  {U Z : Panel K w T t} {a b c n n₂ : Nat}
  {B Q X : Group α} {q : List (Group α)} {P : Pins K}

namespace HighJoin
variable (h : HighJoin K w l r B q a b)
    (active : K.kind (F.count R)≠.passive)
include h active

theorem preceding (mem : F∈l) : F.hi<a := by
  have order := h.order
  have yes := (K.mem_runs w).mp (show F∈K.runs w by
    rw [order,List.append_assoc];exact List.mem_append_left _ mem)
  have := K.wide
  have := K.scales
  have := g.positive
  have := yes.offset
  have := yes.span
  have := h.previous mem
  apply Nat.lt_of_not_ge
  intro before
  have incident := yes.exposed (a:=a) (by omega) before
  have := incident.long active (h.left.limit yes before)
  have := K.margins
  have := Nat.le_mul_of_pos_right (40*K.C) yes.positive
  have := yes.inner (by omega)
  have := yes.small
  omega

theorem following (safe : SignedRight K w b) (mem : F∈r) : b<F.lo := by
  have yes := (K.mem_runs w).mp (show F∈K.runs w by
    rw [h.order];exact List.mem_append_right _ mem)
  have := K.wide
  have := g.positive
  have := yes.span
  have := yes.inner (by omega)
  have after := h.beyond mem
  apply Nat.lt_of_not_ge
  intro short
  have := (yes.exposed short (by omega)).armed active safe
  have := yes.west_short after
  omega

theorem only (safe : SignedRight K w b) (mem : F∈Group.runs B q) :
    q=[] ∧ F=B.run := by
  have left := h.left.age h.list.good h.first
  have last := h.last
  have chain := h.chain
  revert mem
  cases chain with
  | final =>
    intro mem
    exact ⟨rfl,by simpa [Group.runs] using mem⟩
  | @cons B X q met _ _ _ rest =>
    intro mem
    change F∈B.run::Group.runs X q at mem
    have := met.tiny
    rcases List.mem_cons.mp mem with rfl|later
    · have := Nat.le_mul_of_pos_right B.y met.left.1.positive
      have := K.scales
      have := g.positive
      exact (active (met.left.passive (by omega))).elim
    exact (active (rest.passive safe.quiet last (by omega) later)).elim

end HighJoin
end
end GSH.Mixed.Geom
