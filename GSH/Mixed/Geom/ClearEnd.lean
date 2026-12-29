module

public import GSH.Mixed.Geom.After

@[expose] public section

/-!
A natural break is retained when the first support possibly
overlapping that break has no deletion. No condition is needed
on later supports. The final, partial-copy case is included.
-/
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
namespace Panel
variable {B : Panel K w T t}

theorem local_view {n : Nat} {r : Word (Decorated α M)}
    (active : B.frame.kind≠.passive)
    (read : decorated T B.rest=(part w B.date n).map (fun x => (x,none))++r)
    (earlier : B.stop≤i) (later : i+B.date<B.stop+n) (bound : n≤w.length) :
    base T R.letter t i=(line R.letter w ((B.date:Int)+i-B.stop),none) := by
  have e := after_plain T R.letter (u:=B.left++B.frame.emit) B.text (B.final_gap active) read (i:=i-B.stop)
    (by rw [part_length w bound];omega)
  rw [B.prefix_size,Nat.add_sub_of_le earlier,
    line_part R.letter w B.date n _ (by omega) (by omega)] at e
  unfold shift at e
  rw [e]
  congr 2
  omega

theorem clear_tail {n : Nat} {r : Word (Decorated α M)}
    (active : B.frame.kind≠.passive)
    (read : decorated T B.rest=(part w B.date n).map (fun x => (x,none))++r)
    (all : n-B.date ≤ Tape.delay B.rest)
    (more : B.run.hi<n ∨ n=w.length ∧ r=[]) (bound : n≤w.length) :
    B.LiteralEnd := by
  have := B.ok.run.support.right
  have := B.point
  have := B.leave
  have := B.ok.inner
  have := B.geometry
  have passed : B.run.hi≤n := by rcases more with l|⟨e,_⟩ <;> omega
  refine ⟨by omega,fun i lo hi => Panel.local_view active read lo (by omega) bound,?_,?_⟩
  · intro after
    have l : B.run.hi<n := by rcases more with l|⟨e,_⟩ <;> omega
    rw [Panel.local_view active read (by omega) (by omega) bound,
      show (B.date:Int)+B.last-B.stop=(B.run.hi:Int) by omega]
  · intro endAt
    rcases more with l|⟨rfl,rfl⟩
    · omega
    have size := congrArg List.length read
    rw [decorated_length,List.append_nil,List.length_map,part_length w (Nat.le_refl _)] at size
    have full : (letters t).length=B.stop+(letters B.rest).length := by
      conv => lhs; rw [B.text,letters_append,List.length_append]
      exact congrArg (·+(letters B.rest).length) B.prefix_size
    rw [base_end (by omega)]
    simp

theorem before_end (active : B.frame.kind≠.passive)
    (raw : B.rest=Tape.plain (part w B.date w.length)) : B.LiteralEnd := by
  apply clear_tail (n:=w.length) (r:=[]) active
  · rw [raw,decorated_plain,List.append_nil]
  · have e := delay_plain (M:=M) (D:=D) (d:=g.d) (part w B.date w.length) []
    rw [List.append_nil,part_length w (Nat.le_refl _),delay,Nat.add_zero] at e
    rw [raw,e]; exact Nat.le_refl _
  · exact Or.inr ⟨rfl,rfl⟩
  · exact Nat.le_refl _

theorem before_straight {y : Run α → Prior → D}
    (active : B.frame.kind≠.passive) (ordered : B.run.Before F)
    (next : F.Ready K w (B.run.after K w B.prior))
    (short : (F.plan K w (B.run.after K w B.prior)).del K=0)
    (raw : B.rest=K.step w T y (B.run.after K w B.prior) F++v) : B.LiteralEnd := by
  apply clear_tail (n:=F.output K w (B.run.after K w B.prior))
    (r:=(scan T (Tape.lastGap T (K.step w T y (B.run.after K w B.prior) F)) v).1) active
  · rw [raw,decorated_append,next.step_plain short]
    rfl
  · rw [raw,next.step_delay short]
    exact Nat.le_refl _
  · have := K.wide
    have := g.positive
    have := B.ok.run.ordered next.run (by omega) ordered
    have := next.run.span
    have := next.run.offset
    have := next.port_trims
    exact Or.inl (by omega)
  · exact next.within

end Panel
end
end GSH.Mixed.Geom
