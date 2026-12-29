module

public import GSH.Mixed.Geom.FirstBreak

@[expose] public section

/-! Single-support test (13.9). The positional hypotheses use
only the scalar and actual tape observations. In particular the
earlier raw origin need not be reconstructed by a ruler. -/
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
variable {a b q a' b' q' k s₀ : Nat} {f f' : Line α} {B Q : Panel K w T t}
  {y : Run α → Prior → D}

theorem Panel.start_bound {B : Panel K w T A.text}
    (site : A.line.site x) (live : x<A.stop) (right : A.ruler.scalar x≤B.stop+10*g.d) :
    (A.ruler.scalar x:Int)≤B.nominalStart+2*s.δ := by
  have := A.space.facts
  have := A.space.large
  have := A.ruler.close x
  have := B.geometry
  by_cases early : B.start+1+s.δ+10*s.R≤x
  · have low : GSH.Sites.Low s A.observed (B.start+1) B.stop :=
      B.interior.low A.space.align
    exact (A.vacant low early (by omega) live site).elim
  omega

structure Criterion (B : Panel K w T t) (s : GSH.Sites.Scale) (s₀ k b q : Nat) (f : Line α)
    : Prop where
  probe : FirstBreak T R t (s₀+k) b q f
  room : s₀+k+20*g.d<b
  cover : B.Covers (s₀+k) b q f
  lower : (s₀:Int)≤B.nominalStart+5*s.δ+2*k
  upper : B.nominalStart≤(s₀:Int)+5*s.δ+2*k
  before : B.nominalStop≤b+20*g.d
  after : b≤B.nominalStop+20*g.d

namespace Criterion

theorem make {B : Panel K w T A.text}
    (site : A.line.site x) (live : x<A.stop)
    (probe : FirstBreak T R A.text (A.ruler.scalar x+k) b q f)
    (room : A.ruler.scalar x+k+20*g.d<b)
    (cover : B.Covers (A.ruler.scalar x+k) b q f) :
    Criterion B s (A.ruler.scalar x) k b q f := by
  have := cover.left
  have := cover.right
  have := B.geometry
  have := A.space.facts
  have := A.space.large
  have start := Panel.start_bound (B:=B) site live (by omega)
  have r := cover.right_break (by omega) probe.fails
  exact ⟨probe,room,cover,by omega,by omega,r.2.1,r.2.2⟩

theorem small (site : A.line.site x) (live : x<A.stop)
    (probe : FirstBreak T R A.text (A.ruler.scalar x+k) b q f)
    (tiny : q≤K.Q₀) (text : A.text=K.project w T y)
    (room : A.ruler.scalar x+k+4*K.pre≤b) :
    ∃ B : Panel K w T A.text, B.Actual y ∧ Criterion B s (A.ruler.scalar x) k b q f := by
  have := g.positive
  have := K.wide
  obtain ⟨B,h,cover⟩ := probe.enclose tiny text room
  exact ⟨B,h,make site live probe (by omega) cover⟩

variable (h : Criterion B s s₀ k b q f)
include h

theorem unique (actual : B.Actual y) (other : Q.Actual y)
    (test : Criterion Q s s₀ k b' q' f') : q=q' ∧ f=f' ∧ b=b' ∧ B=Q := by
  have := h.room
  have := test.room
  obtain ⟨rfl,rfl,rfl⟩ := h.probe.probes test.probe (by omega)
  exact ⟨rfl,rfl,rfl,h.cover.unique actual other test.cover h.room⟩

theorem stable (read : FirstBreak T R t a' b' q' f')
    (lo : a'≤s₀+k+g.d) (hi : s₀+k+3*g.d≤b') :
    q=q' ∧ f=f' ∧ b=b' := by
  have := h.room
  exact h.probe.probes read (by omega)

end Criterion
end
end GSH.Mixed.Geom
