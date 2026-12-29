module

public import GSH.Mixed.Geom.WestBuild

@[expose] public section

/-! Replacing the unknown end by a plain fragment changes
neither the contact coordinate nor any output preceding
the last end collar. -/
set_option autoImplicit false
namespace GSH.Mixed.Geom
open GSH.Avoider GSH.High GSH.Mix.Period
open scoped Classical
noncomputable section

variable {α M V D D' : Type} {L : Nat} {g : RawScale} {T : Action α M V}
  {R : Raw α g} {s : GSH.Sites.Scale} {C : Code α M}
  {A : Timeline T R s C L D} {K : Control R} {w : Word α}
  {t : Tape α M D g.d} {F : Run α} {p : Prior} {i j x z : Nat}

open Tape
variable {l m r : List (Run α)} {y : Run α → Prior → D}
  {U Z : Panel K w T t} {a b c n n₂ : Nat}
  {B Q X : Group α} {q : List (Group α)}

variable {G H : Run α} {d k : Nat} {w' w'' : Word α} {y' : Run α → Prior → D}
variable {P : Pins K} {e : Nat} {l' r' : List (Run α)}

structure Balance (K : Control R) (w : Word α) (a c : Nat) : Prop where
  live : a≤w.length
  place : c+K.loss w .first (K.closedRuns w a)=a
  first : ∀ F : Run α, ∀ r, K.runs w=K.closedRuns w a++F::r →
    ∀ p, a+(F.plan K w p).del K*F.q≤F.hi

namespace Balance

theorem direct (inc : Incoming K w a) (out : Outgoing K w a) (live : a≤w.length) :
    Balance K w a (K.coord w a) := by
  have := K.scales
  have := g.positive
  have short : ∀ F : Run α, F.Yes R w (2*K.pre) → F.lo≤a → a≤F.hi → F.count R<g.period :=
    fun _ yes early late => by have := out.after yes early (inc.before yes late);omega
  refine ⟨live,?_,?_⟩
  · obtain ⟨r,pos,late⟩ := K.closed_prefix w a
    have clean : Unchanged R r a := by
      intro F mem past
      have yes := (K.mem_runs w).mp (show F∈K.runs w by rw [pos];exact List.mem_append_right _ mem)
      have := yes.offset
      exact short _ yes (by omega) (late _ mem)
    have total := K.coord_add w a
    rw [pos,K.drift_append,(K.closed_valid w a).drift_loss (K.closed_cut w a),
      clean.no_drift K w _ (Nat.le_refl _),Nat.add_zero] at total
    exact total
  intro F r pos p
  have valid := K.run_valid w
  rw [pos] at valid
  have yes := valid.split.2.ready.run
  have right : a≤F.hi := by
    apply Nat.le_of_not_gt
    intro before
    have ord := K.runs_sorted w
    rw [pos] at ord
    exact Run.Before.irrefl F ((List.pairwise_append.mp ord).2.2 F
      ((K.closed_mem w a).mpr ⟨yes,before⟩) F List.mem_cons_self)
  by_cases first : F.lo≤a
  · have zero : (F.plan K w p).del K=0 := Plan.del_lt (short _ yes first right)
    rw [zero,Nat.zero_mul,Nat.add_zero]
    exact right
  have size : (F.plan K w p).del K≤F.count R := by
    rcases (F.plan K w p).del_cases K with z|⟨_,_,d⟩
    · omega
    change _=F.count R at d
    omega
  have := yes.offset
  have := K.wide
  have := yes.inner (by omega)
  have := Nat.mul_le_mul_right F.q size
  unfold Run.stop Run.pos at *
  omega

theorem length (h : Balance K w a c) (T : Action α M V) (y : Run α → Prior → D) :
    headAt (K.westTape w a T y)=c := by
  have := (K.closed_valid w a).interval_length T y (K.closed_cut w a) h.live
  simp only [show Prior.first.out=0 from rfl,Nat.zero_add] at this
  have := h.place
  unfold headAt Control.westTape
  omega

end Balance
end
end GSH.Mixed.Geom
