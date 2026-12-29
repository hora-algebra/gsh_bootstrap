module

public import GSH.Service.Continuity
public import GSH.Mixed.Geom.SmoothCommon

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

def SmoothPrompt (F : Almanac T R s C L Y) (S : Station K P) (B : Board K H Y g.d) :=
  ∀ {t u i}, F.SmoothCommon S t u i →
    F.highData S B t i=F.highData S B u i ∧
    Seen ((F.line t).next i) (F.requestAt S B t i) (F.requestAt S B u i)

theorem smooth_of_calls (laws : Laws T)
    (c : ∀ {t u i}, F.SmoothCommon S t u i → B.calls t i=B.calls u i)
    (w : ∀ {t u i v}, F.SmoothCommon S t u i →
      (F.highData S B t i).bind Steady.start=some v →
      Seen ((F.line t).next i) (B.path t i v) (B.path u i v)) : F.SmoothPrompt S B := by
  intro t u i k
  have e := k.data_eq B laws (c k)
  refine ⟨e,?_⟩
  have s : F.clearance S B t i=F.clearance S B u i := by simp only [clearance,e]
  rw [requestAt,requestAt,←s]
  apply Seen.add
  rw [whereAt,whereAt,←e]
  cases h : (F.highData S B t i).bind Steady.start with
  | none => exact .inl k.scalar
  | some v => exact w k h

theorem SmoothPrompt.prompt {B : Board K H Y g.d}
    (h : F.SmoothPrompt S B) : F.Prompt S B := by
  intro t u i k
  exact h ⟨k.ok,k.wf,k.past.smooth _,k.other⟩

namespace SmoothCommon
variable {B} (k : F.SmoothCommon S t t' i) (h : F.SmoothPrompt S B)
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

end SmoothCommon
end Almanac
end
end GSH.Mixed.Cold
