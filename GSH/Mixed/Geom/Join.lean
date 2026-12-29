module

public import GSH.Mixed.Geom.Chronology

@[expose] public section

/-!
The representative gap in (12.5). An empty middle list models
an immediate contact and a nonempty list models a full chain
of intervening pads. Signed distances allow extrapolated origins
in the short overlap of two neighboring deletions.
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

variable {l m r l' r' : List (Run α)} {a b : Nat}
  {q : List (Group α)} {B Q : Group α} {U Z : Panel K w T t}
  {y : Run α → Prior → D}

structure Join (K : Control R) (w : Word α) (l m r : List (Run α)) (a b : Nat) : Prop where
  order : K.runs w=l++m++r
  move : a+K.loss w (K.next w .first l) m=b

namespace Join

def contact (K : Control R) (w : Word α) (l : List (Run α)) (a : Nat) :=
  (a:Int)-K.loss w .first l

theorem direct (order : K.runs w=l++r) (a : Nat) : Join K w l [] r a a :=
  ⟨by simpa using order,rfl⟩

theorem chain (h : Group.Chain K w B q)
    (order : K.runs w=l++Group.runs B q++r)
    (enter : (K.next w .first l).out≤B.first R) :
    Join K w l (Group.runs B q) r (B.first R) (Group.endAt R B q) := by
  have valid := K.run_valid w
  rw [order] at valid
  exact ⟨order,h.loss valid.split.1.split.2.ready enter⟩

variable (h : Join K w l m r a b)
include h

theorem displacement : contact K w l a=contact K w (l++m) b := by
  unfold contact
  rw [Control.loss_append]
  have := h.move
  omega

theorem length : a≤b := by have := h.move;omega

theorem sender (bound : U.At y l' (m++r))
    (group : B.Good K w) (e : U.run=B.run) (atPoint : B.last R=a) :
    (U.nominalStop:Int)-(B.y:Int)*B.run.q=contact K w l a := by
  have prior : l=l'++[U.run] := by
    apply List.append_cancel_right (bs:=m++r)
    simpa [List.append_assoc] using h.order.symm.trans bound.split
  have shift := bound.shift.2
  have rate : K.loss w .first l=K.loss w .first l'+U.erased*U.run.q := by
    rw [prior,Control.loss_append,Control.loss,Control.loss,Nat.add_zero,←bound.fromPrior]
    rfl
  have := U.leave
  have := group.right_length
  rw [←e] at this
  unfold Panel.nominalStop contact
  rw [←e]
  omega

theorem receiver (bound : Z.At y (l++m) r')
    (e : Z.run=Q.run) (atPoint : Q.first R=b) :
    Z.nominalStart+(Q.x:Int)*Q.run.q=contact K w l a := by
  rw [h.displacement]
  have := bound.shift.1
  have := Z.enter
  have lim := Group.Good.left_length Q R
  rw [←e] at lim
  unfold Panel.nominalStart contact
  rw [←e]
  omega

end Join
end
end GSH.Mixed.Geom
