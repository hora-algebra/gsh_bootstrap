module

public import GSH.Mixed.Geom.Junction

@[expose] public section

/-!
Move one erasure to its physical pad block. This only concerns
the retained letters. The product stamps and all ordered port
operations keep their original positions.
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

namespace Group.Good
variable {B : Group α} {n : Nat}
variable (h : B.Good K w) (small : B.Small g) (enter : p.out≤B.first R)
include h small enter

theorem ports :
    B.run.input R p≤B.first R ∧ B.run.eraseEnd K w p≤B.last R :=
  h.before (by unfold Small at small; have := K.scales;omega) enter

theorem move :
    part w (B.run.eraseEnd K w p) (B.last R) = part w (B.run.input R p) (B.first R) := by
  let t := B.run.entry R p
  let d := B.z*g.period
  have i : t≤B.x := h.entry enter
  have e : (B.run.plan K w p).e K=t+d := by
    change t+(B.run.plan K w p).del K=t+d
    rw [h.delete small enter]
  have bound : B.x+d≤B.run.count R := by unfold d;have := h.2;omega
  have := K.wide
  have := g.positive
  have left := h.1.part (x:=t) (m:=B.x-t) (by omega) (by omega)
  have right := h.1.part (x:=t+d) (m:=B.x-t) (by omega) (by omega)
  rw [Nat.add_sub_of_le i] at left
  rw [show t+d+(B.x-t)=B.x+d by omega] at right
  rw [Run.eraseEnd,e]
  exact right.trans left.symm

theorem loss :
    B.first R + (B.run.plan K w p).del K*B.run.q=B.last R := by
  rw [h.delete small enter,length B R]

theorem left_right (ready : B.run.Ready K w p)
    (later : B.run.output K w p≤n) (enough : B.last R≤n) :
    part w p.out (B.run.input R p) ++
      part w (B.run.eraseEnd K w p) (B.run.output K w p) ++
      part w (B.run.output K w p) n =
    part w p.out (B.first R) ++ part w (B.last R) n := by
  have ok := h.ports small enter
  rw [List.append_assoc,part_append w ready.early.2.2.1 later,
    ←part_append w ok.2 enough,h.move small enter,←List.append_assoc,
    part_append w ready.early.1 ok.1]

theorem shift_step (ready : B.run.Ready K w p)
    (later : B.run.output K w p≤n) (enough : B.last R≤n)
    (T : Action α M V) (y : Run α → Prior → D) :
    Tape.letters (K.step w T y p B.run) ++ part w (B.run.output K w p) n =
      part w p.out (B.first R) ++ part w (B.last R) n := by
  rw [Control.step_letters T y ready]
  exact h.left_right small enter ready later enough

end Group.Good
end
end GSH.Mixed.Geom
