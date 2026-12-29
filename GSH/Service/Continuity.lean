module

public import GSH.Service.Common

@[expose] public section

/-!
Only the selected branch must disclose its directed point by the
next visit. Outside the used range the branch need only agree
that the threshold has not been reached.
-/
set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Geom.Tape Avoider Dispatch PacketSpec
open scoped Classical
noncomputable section
variable {A M V H Y E : Type} {T : Action A M V} {p : Param}
    {s : GSH.Sites.Scale} {g : RawScale} {R : Raw A g}
    {C : Code A M} {L : Nat}
    {K : Dispatch.Service T p} {P : Pinning.Config E K.n K.τ}
variable (F : Almanac T R s C L Y) (S : Station K P)
namespace Almanac
variable (B : Board K H Y g.d)
    {t t' : Tape A M Y g.d} {i j a : Nat}
open GSH.Recall
variable {F S}

def Prompt (F : Almanac T R s C L Y) (S : Station K P) (B : Board K H Y g.d) :=
  ∀ {t u i}, F.Common S t u i →
    F.highData S B t i=F.highData S B u i ∧
    Seen ((F.line t).next i) (F.requestAt S B t i) (F.requestAt S B u i)

theorem prompt_of_calls
    (c : ∀ {t u i}, F.Common S t u i → B.calls t i=B.calls u i)
    (w : ∀ {t u i v}, F.Common S t u i →
      (F.highData S B t i).bind Steady.start=some v →
      Seen ((F.line t).next i) (B.path t i v) (B.path u i v)) : F.Prompt S B := by
  intro t u i k
  have e := k.data_eq B (c k)
  refine ⟨e,?_⟩
  have s : F.clearance S B t i=F.clearance S B u i := by simp only [clearance,e]
  rw [requestAt,requestAt,←s]
  apply Seen.add
  rw [whereAt,whereAt,←e]
  cases h : (F.highData S B t i).bind Steady.start with
  | none => exact .inl k.scalar
  | some v => exact w k h

namespace Common
variable {B} (k : F.Common S t t' i) (h : F.Prompt S B)
include k h

theorem seen : Seen ((F.line t).next i) (F.firstAt S B t i) (F.firstAt S B t' i) :=
  Seen.scan k.visible.same k.visible.live k.visible.other (h k).2

theorem ok_iff : F.okHigh S B t i ↔ F.okHigh S B t' i := by
  have e := k.seen h
  unfold Seen at e
  simp only [okHigh,k.ok,k.ok',true_and,←k.next]
  omega

theorem same_steady : F.steady S B t i=F.steady S B t' i := by
  simp only [steady,(h k).1]

theorem same_anchor : F.anchor S B t i=F.anchor S B t' i := by
  unfold anchor
  rw [←k.ok_iff h]
  split
  next ok => exact (k.seen h).eq ok.2
  rfl

theorem signs : F.highRow S B t i=F.highRow S B t' i ∧
    F.highColumn S B t i=F.highColumn S B t' i := by
  simp only [highRow,highColumn,k.same_steady h,k.same_anchor h,and_self]

end Common
end Almanac
end
end GSH.Mixed.Cold
