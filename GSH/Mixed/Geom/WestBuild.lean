module

public import GSH.Mixed.Geom.WestSight

@[expose] public section

/-! The unilateral construction is independent of every
unknown future declaration. In particular it may use a
synthetic word ending precisely at the physical cut. -/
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

def WestData (K : Control R) (w : Word α) (a : Nat) (y y' : Run α → Prior → D) :=
  ∀ F : Run α, F.hi<a → ∀ p, F.Ready K w p → y F p=y' F p

namespace WestSight
variable (h : WestSight K w a) (u : Fragment R w w' 0 a) (values : WestData K w a y y')
include h u values

theorem earlier (valid : K.Valid w p l) (early : ∀ F∈l, F.hi<a) (T : Action α M V) :
    K.next w p l=K.next w' p l ∧
    K.stream w T y p l=K.stream w' T y' p l := by
  induction valid with
  | nil => exact ⟨rfl,rfl⟩
  | @cons p F l now _ ih =>
    obtain ⟨time,rest⟩ := ih (fun G mem => early _ (List.mem_cons_of_mem _ mem))
    have finish := early _ List.mem_cons_self
    have fixed := h.fixed u now.run finish
    have := now.inner
    have := now.early
    have gap := u.raw (Nat.zero_le _) now.early.1 (by omega)
    simp only [Control.next,Control.stream,Control.step,time,rest,
      ←fixed.after p,gap,fixed.frame,values _ finish _ now,true_and]

theorem read (T : Action α M V) :
    K.westTape w a T y=K.westTape w' a T y' := by
  obtain ⟨time,rest⟩ := h.earlier u values (K.closed_valid w a)
    (fun F mem => ((K.closed_mem w a).mp mem).2) T
  have gap := u.raw (Nat.zero_le _) (K.closed_cut w a) (Nat.le_refl _)
  rw [Control.westTape,Control.westTape,Control.interval,Control.interval,
    ←u.closed K,rest,gap,time]

omit u values in
theorem clipped (T : Action α M V) (y : Run α → Prior → D) :
    K.westTape w a T y=K.westTape (w.take a) a T y :=
  h.read (Fragment.take R h.live) (fun _ _ _ _ => rfl) T

end WestSight
end
end GSH.Mixed.Geom
