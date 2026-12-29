module

public import GSH.Mixed.Geom.Criterion

@[expose] public section

/-! Exact signed count corrections and the pair of bounds required
in the second arithmetic test and in the small-period terminal test. -/
set_option autoImplicit false
namespace GSH.Mixed.Geom
open GSH.Avoider GSH.High GSH.Mix.Period
open scoped Classical
noncomputable section

variable {α M V D D' : Type} {L : Nat} {g : RawScale} {T : Action α M V}
  {R : Raw α g} {s : GSH.Sites.Scale} {C : Code α M}
  {A : Timeline T R s C L D} {K : Control R} {w : Word α}
  {t u v : Tape α M D g.d} {F : Run α} {p : Prior} {i j x z : Nat}


variable {a b q k s₀ : Nat} {f : Line α} {B : Panel K w T t}

namespace Panel

def offset (B : Panel K w T t) (s₀ b : Nat) : Int :=
  (B.nominalStart-s₀)+(b-(B.nominalStop:Int))

def countAfter (B : Panel K w T t) : Int := (B.run.count R:Int)-B.erased

def correction (B : Panel K w T t) (s₀ k b : Nat) : Int :=
  ((b:Int)-((s₀:Int)+k))/(B.run.q:Int)-B.countAfter

theorem turns (B : Panel K w T t) : ∃ z, B.erased=z*g.period := by
  obtain ⟨i,e⟩ := (B.run.plan K w B.prior).del_divides K
  exact ⟨i,by rw [Nat.mul_comm];exact e⟩

theorem offset_eq (B : Panel K w T t) (s₀ b : Nat) :
    (b:Int)-s₀=B.countAfter*B.run.q+B.offset s₀ b := by
  unfold countAfter offset
  rw [←B.width]
  omega

theorem correction_eq (B : Panel K w T t) (s₀ k b : Nat) :
    B.correction s₀ k b * B.run.q + (((b:Int)-(s₀+k))%B.run.q)=B.offset s₀ b-k := by
  have eq := Int.mul_ediv_add_emod ((b:Int)-((s₀:Int)+k)) B.run.q
  rw [Int.mul_comm] at eq
  have := B.offset_eq s₀ b
  rw [correction,Int.sub_mul]
  omega

end Panel

namespace Criterion
variable (h : Criterion B s s₀ k b q f)
include h

theorem projected :
    (b:Int)-s₀=B.countAfter*q+B.offset s₀ b ∧
    ∃ z : Nat, B.countAfter=(B.run.count R:Int)-z*g.period := by
  obtain ⟨z,e⟩ := B.turns
  refine ⟨by rw [←h.cover.period,B.offset_eq],z,?_⟩
  rw [Panel.countAfter,e,Int.natCast_mul]

theorem error (scale : 100*g.d<s.δ) :
    -(6*(s.δ:Int)+2*k)<B.offset s₀ b ∧ B.offset s₀ b<6*(s.δ:Int)+2*k := by
  have := h.lower
  have := h.upper
  have := h.before
  have := h.after
  unfold Panel.offset
  omega

theorem terminal (scale : 100*g.d<s.δ) :
    ((b:Int)-(s₀+k))/q=B.countAfter+B.correction s₀ k b ∧
    -(7*(s.δ:Int)+3*k)<B.correction s₀ k b ∧ B.correction s₀ k b<7*(s.δ:Int)+3*k := by
  have eq := B.correction_eq s₀ k b
  have := h.error scale
  have := B.ok.run.small
  have q : 0<(B.run.q:Int) := B.least.1
  have := Int.emod_nonneg ((b:Int)-((s₀:Int)+k)) (Int.ne_of_gt q)
  have := Int.emod_lt_of_pos ((b:Int)-((s₀:Int)+k)) q
  refine ⟨by rw [←h.cover.period];unfold Panel.correction;omega,?_⟩
  by_cases pos : 0≤B.correction s₀ k b
  · have := Int.mul_le_mul_of_nonneg_left (show 1≤(B.run.q:Int) by omega) pos
    rw [Int.mul_one] at this
    omega
  · have := Int.mul_le_mul_of_nonneg_left (show 1≤(B.run.q:Int) by omega)
      (show 0≤-B.correction s₀ k b by omega)
    rw [Int.mul_one,Int.neg_mul] at this
    omega

end Criterion
end
end GSH.Mixed.Geom
