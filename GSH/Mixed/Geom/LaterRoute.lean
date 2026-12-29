module

public import GSH.Mixed.Geom.Quiet

@[expose] public section

/-! Any intervening pad in a low-left/high-right contact is
passive by a tiny opposite or the receiving arithmetic. A
later true support reaching back to the seam has that same
tiny opposite, even if it met a chain of deleted pads. -/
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

namespace Group.Chain
variable (h : Chain K w X q)
include h

theorem passive (safe : QuietRight K w b) (last : endAt R X q=b)
    (tiny : X.x*X.run.q<2*g.d) (mem : F∈runs X q) :
    K.kind (F.count R)=.passive := by
  induction h with
  | @final X good small =>
    have e : F=X.run := by simpa [runs] using mem
    subst F
    exact safe.pad good tiny last
  | @cons X Q q met _ _ _ _ ih =>
    change F∈X.run::runs Q q at mem
    have := met.tiny
    rcases List.mem_cons.mp mem with rfl|inside
    · have := K.scales
      have := g.positive
      have := Nat.le_mul_of_pos_right X.x met.left.1.positive
      have := Nat.le_mul_of_pos_right X.y met.left.1.positive
      exact met.left.passive (by omega)
    exact ih last (by omega) inside

end Group.Chain

namespace Route
variable (route : Route P w (l++[B.run]) r (B.last R) b m)
    (send : Group.Sender K w B)
include route send

theorem passive (safe : QuietRight K w b) (mem : F∈m) :
    K.kind (F.count R)=.passive := by
  cases route with
  | direct => contradiction
  | @middle X q ord chain enter close tail first last =>
    have order := K.runs_sorted w
    rw [ord] at order
    have pair := (List.pairwise_append.mp (List.pairwise_append.mp order).1).2.2
    have before := pair B.run (by simp) X.run List.mem_cons_self
    have joined : Group.Meets K w B X := ⟨send.good,chain.good,before,first.symm⟩
    have := joined.tiny
    exact chain.passive safe last (by omega) mem

theorem later (mem : F∈r) : b<F.start R+2*g.d := by
  have order := K.runs_sorted w
  rw [route.join.order] at order
  have pair := (List.pairwise_append.mp order).2.2
  have yes := (K.mem_runs w).mp (show F∈K.runs w by
    rw [route.join.order];exact List.mem_append_right _ mem)
  have := K.wide
  have := g.positive
  cases route with
  | direct _ e =>
    have earlier := pair B.run (by simp) F mem
    have := send.good.1.ordered_aligned yes (by omega) (by omega) earlier
    have := send.good.bounds
    omega
  | @middle X q ord chain enter close tail first last =>
    obtain ⟨u,e⟩ := Group.ends X q
    have earlier := pair (Group.terminal X q).run (by rw [e];simp) F mem
    have := chain.last_good.1.ordered_aligned yes (by omega) (by omega) earlier
    have := chain.last_good.bounds
    have := Group.terminal_last R X q
    omega

theorem near (guard : CoverRight R w b n₂) (room : b+3*g.d<n₂)
    (act : Z.Actual y) (mem : Z.run∈r) (reach : Z.nominalStart≤(K.coord w b:Int)) :
    Z.run.start R≤b ∧ b<Z.run.start R+2*g.d := by
  refine ⟨?_,route.later send mem⟩
  have := Z.geometry
  have := Z.enter
  have := act.coords
  have := (send.strip route guard).fix n₂ guard.1 (Nat.le_refl _)
  by_cases inwards : b≤Z.first
  · have early : Z.first<n₂ := by
      apply Nat.lt_of_not_ge
      intro endAt
      have := K.coord_mono w endAt
      omega
    have := (send.strip route guard).fix Z.first inwards (Nat.le_of_lt early)
    unfold Panel.nominalStart at reach
    omega
  omega

end Route
end
end GSH.Mixed.Geom
