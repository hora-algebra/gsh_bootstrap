module

public import GSH.Mixed.Geom.MicroBare

@[expose] public section

/-! Uniform upper bound for the first right marker, in the
physical word or in the projected tape. -/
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
variable {U₀ Z₀ : Panel K w T A.text} {θ : Nat}

open GSH.Mix.Microscopic GSH.Mix.Runs
variable {d h k : Nat} {B₀ : GSH.Orbit.Lamp α} {τ : Int}

theorem first_micro {f : Line α} (small : B₀.Q≤(d:Int))
    (space : c+20*d≤h)
    (rough : ¬ Low d ((c:Int)+2*d) ((h:Int)-6*d) f) :
    ∃ τ, Next (B₀.right f) c τ ∧ τ+B₀.k+4*(d:Int)≤h := by
  have avail : ∃ z, (c:Int)≤z ∧ B₀.right f z ∧ z+B₀.k+4*(d:Int)≤h := by
    have := B₀.bound
    have := B₀.look
    have := B₀.bp
    have := B₀.spacing
    have nq := Int.mul_nonneg (Int.natCast_nonneg B₀.n) (Int.le_of_lt B₀.spacing)
    apply Classical.byContradiction
    intro miss
    have low := B₀.marks.no_past (f:=f) (l:=(c:Int)+2*d+20*B₀.B)
      (u:=(h:Int)-6*d) B₀.spacing (by omega)
      (fun i a b hit => miss ⟨i-B₀.k,by omega,by
        unfold GSH.Orbit.Lamp.right GSH.Orbit.Lamp.left
        rw [Int.sub_add_cancel]
        exact hit,by omega⟩)
    rw [Int.add_sub_cancel] at low
    obtain ⟨q,t,pos,bound,per,eq⟩ := low
    exact rough ⟨q,t,pos,by omega,per,eq⟩
  obtain ⟨z,after,yes,early⟩ := avail
  obtain ⟨x,left,mark,first⟩ := earliest (P:=B₀.right f) ⟨z,after,yes⟩
  have nx : Next (B₀.right f) c x :=
    ⟨mark,left,fun i m lo => Int.le_of_not_gt (fun e => first i lo e m)⟩
  have := nx.2.2 _ yes after
  exact ⟨x,nx,by omega⟩

namespace Straight
variable (fixed : Straight K w b n₂) (text : t=K.project w T y)
    (bare : Bare R w b n₂ k) (room : b+k*g.d+20*g.d≤n₂)
    (small : B₀.Q≤(g.d:Int))
include fixed text bare room small

theorem marker :
    ∃ τ, Next (B₀.right (line R.letter (letters t))) (K.coord w b) τ ∧
      τ+B₀.k+4*(g.d:Int)≤K.coord w n₂ := by
  have := fixed.fix n₂ (by omega) (by omega)
  exact first_micro small (by omega) (fixed.far text bare room)

theorem by_marker (next : Next (B₀.right (line R.letter (letters t))) (K.coord w b) τ) :
    τ+B₀.k+4*(g.d:Int)≤K.coord w n₂ := by
  obtain ⟨t',other,limit⟩ := fixed.marker text bare room small
  rw [GSH.Mix.Aligned.next_unique next other]
  exact limit

end Straight
end
end GSH.Mixed.Geom
