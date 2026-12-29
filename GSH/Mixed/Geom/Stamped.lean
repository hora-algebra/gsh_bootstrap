module

public import GSH.Mixed.Geom.ExtraMark

@[expose] public section

/-! Projected coordinates of all three explicit mark causes
on one actual group, measured from the physical joined gap. -/
set_option autoImplicit false
namespace GSH.Mixed.Geom
open GSH.Avoider GSH.High GSH.Mix.Period
open scoped Classical
noncomputable section

variable {α M V D D' : Type} {L : Nat} {g : RawScale} {T : Action α M V}
  {R : Raw α g} {s : GSH.Sites.Scale} {C : Code α M}
  {A : Timeline T R s C L D} {K : Control R} {w : Word α}
  {t u v : Tape α M D g.d} {F : Run α} {p : Prior} {i j x z : Nat}

variable {l r : List (Run α)} {y : Run α → Prior → D}
  {U V' : Panel K w T t} {B Q : Group α} {a b : Nat} {c : Int}

namespace Panel

theorem Actual.same_run (h : U.Actual y) (k : V'.Actual y) (e : U.run=V'.run) : U=V' := by
  obtain ⟨l,r,h⟩ := h
  obtain ⟨l',r',k⟩ := k
  have om := k.split
  rw [←e] at om
  have sorted := K.runs_sorted w
  rw [h.split] at sorted
  obtain ⟨rfl,rfl⟩ := Run.Before.parts sorted (h.split.symm.trans om)
  exact h.unique k e

theorem Actual.from_head (h : U.Actual y) (s : K.runs w=l++U.run::r) :
    U.At y l r := by
  obtain ⟨u,v,h⟩ := h
  have sorted := K.runs_sorted w
  rw [h.split] at sorted
  obtain ⟨rfl,rfl⟩ := Run.Before.parts sorted (h.split.symm.trans s)
  exact h

theorem Explicit.erased (h : U.Explicit x) : 0<U.erased := by
  rcases h with ⟨_,e|e⟩|⟨_,e⟩
  · exact (of_decide_eq_true e).2.1
  · exact (of_decide_eq_true (U.front.mp e).1).1
  · exact (of_decide_eq_true (U.back.mp e).1).1

theorem Explicit.long (h : U.Explicit x) : g.period≤U.run.count R := by
  apply Nat.le_of_not_gt
  intro short
  have eq : U.erased=0 := Plan.del_lt short
  exact Nat.ne_of_gt h.erased eq

theorem Explicit.range (h : U.Explicit x) : U.start≤x ∧ x≤U.stop := by
  have := U.bounds
  rcases h with ⟨l,_⟩|⟨r,_⟩ <;> omega

end Panel

def seamMargin (K : Control R) := (K.τ₀+400)*K.Q₀

structure Group.Trace (K : Control R) (w : Word α)
    (B : Group α) (p : Prior) (c : Int) (i : Nat) : Prop where
  valid : B.Good K w
  small : B.Small g
  entry : p.out≤B.first R
  cap : Group.Cap K w B p
  close : Group.Close K w B p
  place : (i:Int)+B.first R=c+B.run.input R p

theorem Group.Trace.marked (trace : Group.Trace K w B U.prior c U.start)
    (eq : U.run=B.run) (h : U.Explicit x) :
    (x:Int)≤c ∧ c≤(x:Int)+seamMargin K := by
  have place := trace.place
  rw [←eq] at place
  change (U.start:Int)+B.first R=c+U.first at place
  have entered := (trace.valid.ports trace.small trace.entry).1
  rw [←eq] at entered
  change U.first≤B.first R at entered
  have delta := trace.valid.loss trace.small trace.entry
  rw [←eq] at delta
  change B.first R+U.erased*U.run.q=B.last R at delta
  have := U.advance
  have := U.relation
  have pos (stamp : (U.run.plan K w U.prior).stamp K=true) :
      (U.run.q≤K.Q₀ → B.last R≤U.edge+seamMargin K) ∧
      (K.Q₀<U.run.q → U.date=B.last R) := by
    rw [Panel.edge,Panel.date,eq]
    rw [eq] at stamp
    exact trace.cap.positions (eq ▸ U.ok) stamp
  rcases h with ⟨x',e|e⟩|⟨x',e⟩
  · have near := trace.close (by rw [←eq];exact e)
    rw [←eq] at near
    change B.first R≤U.first+400*K.Q₀ at near
    rw [seamMargin,Nat.add_mul]
    omega
  · obtain ⟨stamp,tiny⟩ := U.front.mp e
    have := (pos stamp).1 tiny
    omega
  · obtain ⟨stamp,large⟩ := U.back.mp e
    have := (pos stamp).2 large
    omega

end
end GSH.Mixed.Geom
