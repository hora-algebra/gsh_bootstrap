module

public import GSH.Mixed.Geom.Firm

@[expose] public section

/-! From corresponding earlier outputs every strict future
frame agrees literally. For the first visible input we only
use the two explicit quantities tested from the past. -/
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

variable {p' : Prior} {F' G' : Run α} {t' : Tape α M D g.d}
  {A' : Timeline T R s C L D} {U' : Panel K w' T t'} {z' : Nat}


structure Inputs (R : Raw α g) (F G : Run α) (p p' : Prior) : Prop where
  index : F.entry R p=G.entry R p'
  near : p.near (F.start R) g.d=p'.near (G.start R) g.d

structure Previous (a b : Nat) (p p' : Prior) : Prop where
  out : p.out+b=p'.out+a
  last : ∃ l r, p.last=some l ∧ p'.last=some r ∧ l+b=r+a

namespace Firm
variable (h : Firm K w w' a b F G)
include h

theorem template : F.template R=G.template R := by
  rw [←h.ok.block,←h.good.block,h.phase,h.period]

theorem inputs (past : Previous a b p p') : Inputs R F G p p' := by
  have := h.start
  have := past.out
  obtain ⟨l,r,u,v,t⟩ := past.last
  constructor
  · unfold Run.entry
    rw [h.period,show p.out-F.start R=p'.out-G.start R by omega]
  · simp only [Prior.near,u,v]
    exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_iff];omega)

theorem plan (past : Inputs R F G p p') : F.plan K w p=G.plan K w' p' := by
  rw [Run.plan,Run.plan,h.short,h.count,h.period,h.anchor,past.index,past.near]

theorem frame (past : Inputs R F G p p') (T : Action α M V) (v : D) :
    F.frame K w p T v=G.frame K w' p' T v := by
  simp only [Run.frame,Run.initial,Run.terminal,Run.deleted,h.plan past,h.count,h.period,
    h.phase,h.template,past.index]

theorem input (past : Inputs R F G p p') : F.input R p+b=G.input R p'+a := by
  rw [Run.input,Run.input,past.index,h.pos]

theorem past_of_count (same : (F.plan K w p).v K=(G.plan K w' p').v K) :
    Previous a b (F.after K w p) (G.after K w' p') := by
  refine ⟨?_,_,_,rfl,rfl,h.stop⟩
  change F.output K w p+b=G.output K w' p'+a
  rw [Run.output,Run.output,same,h.pos]

theorem past (op : Inputs R F G p p') : Previous a b (F.after K w p) (G.after K w' p') :=
  h.past_of_count (by rw [h.plan op])

theorem close (bounded : F.count R<g.period) (p p' : Prior) :
    Previous a b (F.after K w p) (G.after K w' p') := by
  have small : (G.plan K w' p').n<g.period := (h.count ▸ bounded : G.count R<g.period)
  have low : (F.plan K w p).n<g.period := bounded
  apply h.past_of_count
  simp only [Plan.v,Plan.chosen,Plan.del_lt low,Plan.del_lt small,ite_true]
  simp only [Run.plan,h.count,h.short] <;> rfl

theorem step (past : Previous a b p p') (lo : a≤p.out) (ready : F.Ready K w p)
    (agree : y F p=y' G p') (T : Action α M V) :
    K.step w T y p F=K.step w' T y' p' G := by
  have op := h.inputs past
  rw [Control.step,Control.step,h.frame op,agree,h.slide.raw lo
    (Nat.le_trans lo ready.early.1) past.out (h.input op)]

end Firm
end
end GSH.Mixed.Geom
