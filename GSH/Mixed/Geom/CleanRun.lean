module

public import GSH.Mixed.Geom.TouchSource

@[expose] public section

/-! An unmarked phased interval on the structural line. At any
deletion well inside a small-period interval, sufficient retained
copies force equality of the two actual phased words. -/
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
variable {a b q : Nat} {f : Line α} {B : Panel K w T t}

structure CleanRun (T : Action α M V) (R : Raw α g)
    (t : Tape α M D g.d) (a b q : Nat) (f : Line α) : Prop where
  least : Least q f
  small : q≤g.d
  read : ∀ i : Nat, a≤i → i<b → observed T R t i=(f i,none)

namespace CleanRun
variable (h : CleanRun T R t a b q f)
include h

theorem plain (l : a≤i) (r : i<b) :
    i<headAt t ∧ ¬Touches t i ∧ ¬bridge T R.letter t i :=
  (signal_clear _ _ _ _).mp (congrArg Prod.snd (h.read i l r))

theorem label (l : a≤i) (r : i<b) : line R.letter (letters t) i=f i := by
  rw [←signal_label T]
  exact congrArg Prod.fst (h.read i l r)

theorem inside (length : a<b) : b≤headAt t := by
  have := (h.plain (i:=b-1) (by omega) (by omega)).1
  omega

theorem sub (l : a≤i) (r : j≤b) : CleanRun T R t i j q f :=
  ⟨h.least,h.small,fun n x y => h.read n (by omega) (by omega)⟩

theorem sees (bound : max a B.start+B.run.q+q ≤ min b B.stop) :
    B.run.q=q ∧ B.phase=f := by
  have e : B.phase=f := by
    apply fine_wilf (l:=(max a B.start:Nat)) (r:=(min b B.stop:Nat))
      B.least.1 h.least.1 B.least.2.1 h.least.2.1 (by omega)
    intro x lo hi
    have u : B.phase x.toNat=f x.toNat :=
      (B.literal (by omega) (by omega)).symm.trans (h.label (by omega) (by omega))
    rwa [Int.toNat_of_nonneg (show 0≤x by omega)] at u
  exact ⟨Int.ofNat_inj.mp (Least.unique (a:=B.least) (b:=h.least) e),e⟩

theorem at_start (lo : a≤B.start) (hi : B.start<b) :
    B.frame.extra=false ∧ B.frame.initial=none := by
  have := (h.plain lo hi).2.1
  have z : ¬(B.frame.extra ∨ B.frame.initial ≠ none) := by
    intro fail
    exact this (Panel.Explicit.touches (B:=B) (Or.inl ⟨rfl,fail⟩))
  simp at z
  exact z

theorem at_end (lo : a≤B.stop) (hi : B.stop<b) : B.frame.terminal=none := by
  apply Classical.byContradiction
  intro fail
  exact (h.plain lo hi).2.1 (Panel.Explicit.touches (B:=B) (Or.inr ⟨rfl,fail⟩))

end CleanRun

namespace Panel

theorem front (B : Panel K w T t) :
    B.frame.initial≠none ↔ (B.run.plan K w B.prior).stamp K ∧ B.run.q≤K.Q₀ := by
  simp [frame,Run.frame,Run.initial]

theorem back (B : Panel K w T t) :
    B.frame.terminal≠none ↔ (B.run.plan K w B.prior).stamp K ∧ K.Q₀<B.run.q := by
  simp [frame,Run.frame,Run.terminal]

theorem saturated (off : (B.run.plan K w B.prior).stamp K=false)
    (deleted : 0<B.erased) : B.start + K.τ₀*B.run.q ≤ B.stop := by
  have h := B.ok.good.saturation off deleted
  change B.start+K.τ₀*B.run.q ≤ B.start+B.frame.writing.length
  rw [Frame.writing_length,frame,B.ok.frame_q]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right B.run.q h) _

theorem saturation_span (off : (B.run.plan K w B.prior).stamp K=false)
    (deleted : 0<B.erased) (small : q≤K.Q₀) :
    B.start+B.run.q+q≤B.stop := by
  have := saturated off deleted
  have r := Nat.mul_le_mul_right B.run.q (show q+1≤K.τ₀ by have := K.early;omega)
  rw [Nat.add_mul,Nat.one_mul] at r
  have := Nat.le_mul_of_pos_right q B.ok.run.positive
  omega

end Panel

theorem CleanRun.deleted (h : CleanRun T R t a b q f)
    (small : q≤K.Q₀) (del : 0<B.erased)
    (lo : a≤B.start) (hi : B.start+3*g.d≤b) :
    B.run.q=q ∧ B.phase=f := by
  have := g.positive
  have := B.ok.run.small
  have := h.small
  by_cases long : B.start+B.run.q+q≤B.stop
  · exact h.sees (by omega)
  have initial := (h.at_start (B:=B) lo (by omega)).2
  have := B.bounds
  have terminal := h.at_end (B:=B) (by omega) (by omega)
  have no : (B.run.plan K w B.prior).stamp K=false := by
    by_cases short : B.run.q≤K.Q₀
    · exact Bool.eq_false_iff.mpr (fun t => (B.front.mpr ⟨t,short⟩) initial)
    exact Bool.eq_false_iff.mpr (fun t => (B.back.mpr ⟨t,by omega⟩) terminal)
  exact (long (Panel.saturation_span no del small)).elim

end
end GSH.Mixed.Geom
