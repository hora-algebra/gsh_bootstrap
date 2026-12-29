module

public import GSH.Mixed.Geom.Join

@[expose] public section

/-!
Both unlike low projections give the same retained gap. Their
one-sided offset bounds need only the respective neighboring
junction, even with a nonempty intervening list of groups.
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
  {q : List (Group α)} {B Q X : Group α} {U Z : Panel K w T t}
  {y : Run α → Prior → D}

namespace Panel

def fromLeft (U : Panel K w T t) (y : Nat) :=
  (U.nominalStop:Int)-(y:Int)*U.run.q

def fromRight (Z : Panel K w T t) (x : Nat) :=
  Z.nominalStart+(x:Int)*Z.run.q

theorem raw_left (group : B.Good K w) (e : U.run=B.run) :
    U.fromLeft B.y-U.stop=(B.last R:Int)-U.date := by
  have := U.leave
  have bound := group.right_length
  rw [←e] at bound
  unfold fromLeft nominalStop
  omega

theorem raw_right (e : Z.run=Q.run) :
    Z.fromRight Q.x-Z.start=(Q.first R:Int)-Z.first := by
  have := Z.enter
  have bound := Group.Good.left_length Q R
  rw [←e] at bound
  unfold fromRight nominalStart
  omega

theorem left_near (m : Group.Meets K w B X) (e : U.run=B.run)
    (active : K.kind (B.run.count R) ≠ .passive) (free : B.Free K) :
    U.stop ≤ U.fromLeft B.y ∧ U.fromLeft B.y ≤ U.stop+3*(g.d:Int) := by
  have ok : B.run.Ready K w U.prior := e ▸ U.ok
  have before := (m.left_only ok active free).1
  have direct : U.date≤B.last R := by
    rw [date,e,m.junction]
    exact Nat.le_trans before m.right.bounds.2.1
  have := U.raw_left m.left e
  have := U.leave
  have := U.frame.endTrim.isLt
  have safe := m.left.last_aligned.bounds.2
  rw [←e] at safe
  omega

theorem right_near (m : Group.Meets K w X Q) (e : Z.run=Q.run)
    (earlier : Z.prior.out≤Q.first R) :
    Z.start ≤ Z.fromRight Q.x ∧ Z.fromRight Q.x ≤ Z.start+2*(g.d:Int) := by
  have below : Z.first≤Q.first R := by
    rw [first,e]
    exact (m.right.1.no_cross m.right.first_aligned).mpr earlier
  have := Z.raw_right e
  have := m.tiny
  have := Group.Good.left_length Q R
  have low := Z.aligned.1.bounds.1
  rw [e] at low
  omega

end Panel

namespace Join
variable (h : Join K w l m r a b)
include h

theorem unlike (left : U.At y l' (m++r)) (right : Z.At y (l++m) r')
    (lg : B.Good K w) (le : U.run=B.run) (re : Z.run=Q.run)
    (start : B.last R=a) (finish : Q.first R=b) :
    U.fromLeft B.y=contact K w l a ∧
    Z.fromRight Q.x=contact K w l a ∧
    U.fromLeft B.y=Z.fromRight Q.x := by
  have u : U.fromLeft B.y=contact K w l a := by
    rw [Panel.fromLeft,le,h.sender left lg le start]
  have z : Z.fromRight Q.x=contact K w l a := by
    rw [Panel.fromRight,re,h.receiver right re finish]
  exact ⟨u,z,u.trans z.symm⟩

theorem full (left : U.At y l' (m++r)) (right : Z.At y (l++m) r')
    {Y : Group α} (lg : Group.Meets K w B X) (rg : Group.Meets K w Y Q)
    (le : U.run=B.run) (re : Z.run=Q.run)
    (start : B.last R=a) (finish : Q.first R=b)
    (active : K.kind (B.run.count R) ≠ .passive) (free : B.Free K)
    (earlier : Z.prior.out≤Q.first R) :
    U.fromLeft B.y=Z.fromRight Q.x ∧
    U.stop≤U.fromLeft B.y ∧ U.fromLeft B.y≤U.stop+3*(g.d:Int) ∧
    Z.start≤Z.fromRight Q.x ∧ Z.fromRight Q.x≤Z.start+2*(g.d:Int) := by
  obtain ⟨_,_,eq⟩ := h.unlike left right lg.left le re start finish
  have l := U.left_near lg le active free
  exact ⟨eq,l.1,l.2,Z.right_near rg re earlier⟩

end Join
end
end GSH.Mixed.Geom
