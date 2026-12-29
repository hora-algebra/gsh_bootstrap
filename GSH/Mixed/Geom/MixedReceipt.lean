module

public import GSH.Mixed.Geom.Routes

@[expose] public section

/-! A high right receiving from a low sender observes the
literal suffix with at most an initial mark. -/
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

namespace Group.Sender
variable (send : Sender K w B) (route : Route P w (l++[B.run]) r (B.last R) b m)
    (guard : CoverRight R w b n₂)
include send route guard

theorem fixed (lo : b≤x) (hi : x≤n₂) :
    K.coord w x+K.loss w .first ((l++[B.run])++m)=x := by
  have prior : K.runs w=l++B.run::(m++r) := by
    rw [route.join.order];simp [List.append_assoc]
  have stable := route.suffix guard send.good rfl rfl
  have e := K.coord_add w x
  rw [route.join.order,K.drift_append,K.drift_append,
    send.after_drift prior (Nat.le_trans route.join.length lo),
    route.drift lo,stable.no_drift K w _ hi,Nat.add_zero,←K.loss_append] at e
  exact e

theorem strip : Straight K w b n₂ := by
  refine ⟨guard.2.1,?_⟩
  intro i lo hi
  have := send.fixed route guard (Nat.le_refl _) guard.1
  have := send.fixed route guard lo hi
  omega

theorem spot : Join.contact K w (l++[B.run]) (B.last R)=(K.coord w b:Int) := by
  have := send.fixed route guard (Nat.le_refl _) guard.1
  rw [route.join.displacement]
  unfold Join.contact
  omega

theorem no_explicit (act : U.Actual y) (past : K.coord w b<x) (early : x<K.coord w n₂) :
    ¬U.Explicit x := by
  intro mark
  have mem := (K.mem_runs w).mpr U.ok.run
  rw [route.join.order] at mem
  rcases List.mem_append.mp mem with pre|after
  · rcases List.mem_append.mp pre with here|middle
    · rcases List.mem_append.mp here with earlier|self
      · have pos : K.runs w=l++B.run::(m++r) := by
          rw [route.join.order];simp [List.append_assoc]
        have valid := K.run_valid w
        rw [pos] at valid
        have := act.date_le pos earlier
        have := send.enter valid.split.2.ready
        have := send.good.bounds
        have := route.join.length
        have := act.coords
        have := K.coord_mono w (show U.date≤b by omega)
        have := mark.range
        omega
      · have e : U.run=B.run := by simpa using self
        have active : U.frame.kind≠.passive := by rw [U.bits.1,e];exact send.active
        obtain ⟨_,a,s,d⟩ := U.ready.active active
        rcases mark with ⟨_,t|t⟩|⟨_,t⟩
        · rw [s] at t;contradiction
        · exact t a
        · exact t d
    · have := route.marks act middle mark
      rw [send.spot route guard] at this
      omega
  exact (act.no_explicit_right (route.suffix guard send.good rfl rfl) after early) mark

theorem receipt (text : t=K.project w T y)
    (past : K.coord w b<x) (early : x+4*g.d≤K.coord w n₂) :
    observed T R t x=(line R.letter w ((b:Int)+x-K.coord w b),none) := by
  have strip := send.strip route guard
  have := g.positive
  have := K.coord_mono w guard.2.1
  have := Control.coord_last text
  have := strip.fix n₂ guard.1 (Nat.le_refl _)
  let i := b+x-K.coord w b
  have range : b≤i ∧ i<n₂ := by unfold i;omega
  have fixed := strip.fix i range.1 (Nat.le_of_lt range.2)
  have spot : K.coord w i=x := by unfold i at *;omega
  have read := (strip.read text range.1 range.2).2
  rw [spot,show (i:Int)=(b:Int)+x-K.coord w b by unfold i;omega] at read
  apply Prod.ext ((signal_label T R.letter t x).trans read)
  apply Classical.byContradiction
  intro mark
  obtain ⟨U,act,e|⟨rfl,active,bad⟩⟩ := Panel.marks text (by omega) mark
  · exact send.no_explicit route guard act past (by omega) e
  exact strip.no_bridge text act active past early bad

end Group.Sender
end
end GSH.Mixed.Geom
