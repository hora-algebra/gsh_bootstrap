module

public import GSH.Mixed.Geom.LongPreview

@[expose] public section

/-! Internal and right-facing groups give the same cap estimate.
A large-period terminal stamp is exactly at the joined seam. -/
set_option autoImplicit false
namespace GSH.Mixed.Geom
open GSH.Avoider GSH.High GSH.Mix.Period
open scoped Classical
noncomputable section

variable {α M V D D' : Type} {L : Nat} {g : RawScale} {T : Action α M V}
  {R : Raw α g} {s : GSH.Sites.Scale} {C : Code α M}
  {A : Timeline T R s C L D} {K : Control R} {w : Word α}
  {t u v : Tape α M D g.d} {F : Run α} {p : Prior} {i j x z : Nat}

variable {a b : Nat} {G : Run α} {B Q : Group α} {P : Pins K}

namespace Plan.Good
variable {U : Plan}

theorem stamped (good : U.Good K) (e : U.stamp K=true) :
    U.v K=U.cap K ∧ U.cap K<U.e K+K.τ₀ := by
  have quiet : K.kind U.n=.passive := Classical.byContradiction
    (fun t => by have := (good.retained t).2.1;rw [this] at e;contradiction)
  have silent : (K.kind U.n).right=false := by rw [quiet];rfl
  have stamp : 0<U.del K ∧ U.m K<K.τ₀ := of_decide_eq_true e
  have low := good.del_ends
  have := stamp.2
  unfold Plan.m at this
  rw [good.v_default silent,Plan.chosen,ite_eq_right (Nat.ne_of_gt stamp.1),
    ite_eq_right (Nat.not_le_of_gt stamp.2)]
  omega

end Plan.Good

namespace Group

def Cap (K : Control R) (w : Word α) (B : Group α) (p : Prior) :=
  let b := B.run.pos R ((B.run.plan K w p).cap K)
  B.last R≤b+400*K.Q₀ ∧ (K.Q₀<B.run.q → b=B.last R)

theorem Meets.cap_ok (h : Meets K w B Q) (long : Q.Many K)
    (small : B.Small g) (enter : p.out≤B.first R) : Cap K w B p := by
  have short : B.x+B.y<g.period := by unfold Small at small;have := K.scales;omega
  unfold Cap
  rw [h.cap long short enter]
  exact ⟨Nat.le_add_right _ _,fun _ => rfl⟩

theorem Good.final_cap (ok : B.Good K w) (test : RightTest P w (B.last R))
    (p : Prior) : Cap K w B p := by
  have first : B.last R≤B.run.stop R := ok.last_aligned.bounds.2
  have last (large : K.Q₀<B.run.q) : B.run.stop R=B.last R := by
    have eq := ok.right_length
    rw [P.no_right ok rfl large test.reject,Nat.zero_mul,Nat.add_zero] at eq
    exact eq
  have cases : (B.run.plan K w p).cap K=B.run.count R ∨
      B.run.Long w K ((B.run.plan K w p).cap K) := by
    rw [Plan.cap]
    split
    · exact Or.inl rfl
    · exact B.run.anchor_cases w K
  unfold Cap
  dsimp only
  rcases cases with eq|k
  · rw [eq]
    exact ⟨Nat.le_trans first (Nat.le_add_right _ _),last⟩
  by_cases large : K.Q₀<B.run.q
  · have eq := test.large_preview ok rfl large k
    exact ⟨by omega,fun _ => eq⟩
  exact ⟨test.small_preview ok rfl (by omega) k,fun h => (large h).elim⟩

theorem Cap.positions (cap : Cap K w B p) (ready : B.run.Ready K w p)
    (stamp : (B.run.plan K w p).stamp K=true) :
    (B.run.q≤K.Q₀ → B.last R≤B.run.eraseEnd K w p+(K.τ₀+400)*K.Q₀) ∧
    (K.Q₀<B.run.q → B.run.output K w p=B.last R) := by
  obtain ⟨eq,size⟩ := ready.good.stamped stamp
  unfold Cap at cap
  dsimp only at cap
  refine ⟨?_,fun large => by rw [Run.output,eq];exact cap.2 large⟩
  intro small
  have near := Run.pos_mono (A:=B.run) (R:=R) (Nat.le_of_lt size)
  rw [B.run.pos_add] at near
  have := Nat.mul_le_mul_left K.τ₀ small
  rw [Nat.add_mul]
  unfold Run.eraseEnd
  omega

end Group
end
end GSH.Mixed.Geom
