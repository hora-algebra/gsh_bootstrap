module

public import GSH.Mixed.Geom.HighSpelling

@[expose] public section

/-! Single-incidence endpoints. An exposed age prevents the
entering port from passing the physical seam, even with no pad
on the endpoint's own phase. Its turn count may or may not be
erased, and the position formulas work in either case. -/
set_option autoImplicit false
namespace GSH.Mixed.Geom
open GSH.Avoider GSH.High GSH.Mix.Period
open scoped Classical
noncomputable section

variable {α M V D D' : Type} {L : Nat} {g : RawScale} {T : Action α M V}
  {R : Raw α g} {s : GSH.Sites.Scale} {C : Code α M}
  {A : Timeline T R s C L D} {K : Control R} {w : Word α}
  {t u v : Tape α M D g.d} {F : Run α} {p : Prior} {i j x z : Nat}

namespace Group
variable {B Q : Group α}

structure Sender (K : Control R) (w : Word α) (B : Group α) : Prop where
  good : B.Good K w
  exposed : 98*g.base≤B.x
  short : B.x+B.y<g.period
  active : K.kind (B.run.count R)≠.passive
  free : B.Free K

structure Receiver (K : Control R) (w : Word α) (Q : Group α) : Prop where
  good : Q.Good K w
  exposed : 98*g.base≤Q.y
  short : Q.x+Q.y<g.period
  right : (K.kind (Q.run.count R)).right

namespace Sender
variable (send : Sender K w B)
include send

theorem large : B.run.lo+2*g.d≤B.last R := by
  have := K.scales
  have := send.good.bounds
  have := send.exposed
  have := Nat.le_mul_of_pos_right B.x send.good.1.positive
  have := Good.left_length B R
  omega

theorem enter (ready : B.run.Ready K w p) : p.out≤B.first R := by
  have := K.scales
  have := send.exposed
  have := Nat.le_mul_of_pos_right B.x send.good.1.positive
  have := Good.left_length B R
  have := ready.early
  have := ready.port_trims
  omega

theorem meet (good : Q.Good K w) (different : B.run≠Q.run)
    (join : B.last R=Q.first R) : Meets K w B Q := by
  have := K.wide
  have := send.large
  have := good.bounds
  by_cases same : B.run.lo=Q.run.lo
  · exact (different (send.good.1.same_start good.1 (by omega) (by omega) same)).elim
  by_cases earlier : Q.run.Before B.run
  · have := good.1.ordered send.good.1 (by omega) earlier
    omega
  exact ⟨send.good,good,by unfold Run.Before at *;omega,join⟩

theorem output (ready : B.run.Ready K w p) :
    B.run.output K w p=B.run.pos R (B.run.short R w) :=
  ready.left_output send.active send.free

theorem before (ready : B.run.Ready K w p) :
    B.run.eraseEnd K w p≤B.last R :=
  (send.good.before send.short (send.enter ready)).2

theorem no_stamp (ready : B.run.Ready K w p) :
    (B.run.plan K w p).stamp K=false ∧ (B.run.plan K w p).extra K=false :=
  (ready.good.retained send.active).2

end Sender

namespace Receiver
variable (recv : Receiver K w Q)
include recv

theorem active : K.kind (Q.run.count R)≠.passive :=
  (Kind.sides _).mpr (Or.inr recv.right)

theorem large : Q.first R+2*g.d≤Q.run.hi := by
  have := K.scales
  have := recv.good.bounds
  have := recv.exposed
  have := Nat.le_mul_of_pos_right Q.y recv.good.1.positive
  have := recv.good.right_length
  omega

theorem many : Q.Many K := by
  have := recv.exposed
  have := recv.good.2
  have := K.margins
  unfold Many
  omega

theorem no_stamp (ready : Q.run.Ready K w p) :
    (Q.run.plan K w p).stamp K=false ∧ (Q.run.plan K w p).extra K=false :=
  (ready.good.retained recv.active).2

theorem meet (good : B.Good K w) (different : B.run≠Q.run)
    (join : B.last R=Q.first R) : Meets K w B Q := by
  have := K.wide
  have := recv.large
  have := good.bounds
  by_cases same : B.run.lo=Q.run.lo
  · exact (different (good.1.same_start recv.good.1 (by omega) (by omega) same)).elim
  by_cases earlier : Q.run.Before B.run
  · have := recv.good.1.ordered good.1 (by omega) earlier
    omega
  exact ⟨good,recv.good,by unfold Run.Before at *;omega,join⟩

end Receiver
end Group
end
end GSH.Mixed.Geom
