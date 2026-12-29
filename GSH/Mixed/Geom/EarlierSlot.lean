module

public import GSH.Mixed.Geom.DirectRamp

@[expose] public section

/-! Exterior active supports near a shifted left. Any such
earlier support beyond the starting margin would coincide
with the claimed power, which would have too few copies. -/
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

theorem Shifted.unarmed (shifted : Shifted P w a F) (short : F.hi<a+2*g.d) :
    K.kind (F.count R)=.passive := by
  have := K.scales
  have := K.wide
  have := g.positive
  have := shifted.support.inner (by omega)
  have := shifted.early
  have less : F.stop R<F.pos R (2*g.base+2*g.d) := by
    rw [F.pos_add]
    have := Nat.le_mul_of_pos_right (2*g.d) shifted.support.positive
    omega
  have count : F.count R<2*g.base+2*g.d :=
    Nat.lt_of_not_ge (fun t => Nat.not_le_of_gt less (Run.pos_mono t))
  apply Classical.byContradiction
  intro active
  have := K.onset _ active
  have := Nat.mod_le (F.count R) g.period
  omega

theorem Shifted.earlier (shifted : Shifted P w a F) (active : U.frame.kind≠.passive)
    (short : U.run.hi<a+2*g.d) : U.run.hi<F.lo+2*g.d := by
  apply Nat.lt_of_not_ge
  intro late
  have := K.wide
  have := g.positive
  have := U.ok.run.extent (by omega)
  have := shifted.past
  have := shifted.support.offset
  have := shifted.live
  have same := shifted.support.unique U.ok.run (by omega)
  subst F
  exact active (shifted.unarmed short)

namespace Group.Receiver

theorem earlier (pos : K.runs w=l++m++Z.run::r)
    (cold : ∀ F∈m, K.kind (F.count R)=.passive)
    (left : U.Actual y) (right : Z.Actual y) (active : U.frame.kind≠.passive)
    (before : U.stop<Z.stop) : U.run∈l := by
  have mem := (K.mem_runs w).mpr U.ok.run
  rw [pos] at mem
  rcases List.mem_append.mp mem with west|east
  · rcases List.mem_append.mp west with prior|middle
    · exact prior
    exact (active (cold _ middle)).elim
  rcases List.mem_cons.mp east with self|last
  · have eq := left.same_run right self
    subst U
    omega
  have := left.after pos (right.from_head pos) last
  have := U.bounds
  omega

theorem margin (recv : Receiver K w Q) (link : Route P w l (Q.run::r) a (Q.first R) m)
    (cold : ∀ F∈m, K.kind (F.count R)=.passive)
    (guard : CoverLeft R w n a) (shifted : Shifted P w a F)
    (left : U.Actual y) (right : Z.Actual y) (e : Z.run=Q.run)
    (active : U.frame.kind≠.passive) (before : U.stop<Z.stop) :
    U.stop+K.loss w .first l≤max n (F.lo+2*g.d) := by
  have pos := link.join.order
  have ord := pos
  rw [←e] at ord
  have mem := earlier ord cold left right active before
  rw [List.append_assoc] at pos
  have short := shifted.earlier active (link.previous recv.good mem)
  have := U.leave
  have := U.ok.inner
  by_cases reached : n<U.stop+K.loss w .first l
  · have := left.early pos (link.on_left guard recv.good rfl rfl) mem reached
    omega
  omega

end Group.Receiver
end
end GSH.Mixed.Geom
