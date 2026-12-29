module

public import GSH.Mixed.Geom.NoLater

@[expose] public section

/-! Unlike low pairings. The raw data give both short ages and
the entire geometric mate predicate. No active opportunity sits
between the two outputs. -/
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

namespace Panel

theorem long (active : U.frame.kind≠.passive) : U.start+80*g.base≤U.stop :=
  Nat.add_le_add_left (U.ready.pure active).1 U.start

theorem Actual.unique_start (left : U.Actual y) (right : Z.Actual y)
    (nonempty : U.frame.kind≠.passive) (active : Z.frame.kind≠.passive)
    (same : U.start=Z.start) : U=Z := by
  have := long nonempty
  have := long active
  have := K.scales
  have := g.positive
  exact left.common right (i:=U.start) (by omega) (by omega) (by omega) (by omega)

theorem Actual.unique_stop (left : U.Actual y) (right : Z.Actual y)
    (nonempty : U.frame.kind≠.passive) (active : Z.frame.kind≠.passive)
    (same : U.stop=Z.stop) : U=Z := by
  have := long nonempty
  have := long active
  have := K.scales
  have := g.positive
  exact left.common right (i:=U.stop-1) (by omega) (by omega) (by omega) (by omega)

structure Mates (U Z : Panel K w T t) (y' x : Nat) : Prop where
  order : U.stop≤Z.start
  west : y'*U.run.q≤3*g.d
  east : x*Z.run.q≤3*g.d
  equal : U.fromLeft y'=Z.fromRight x
  endAt : U.stop≤U.fromLeft y'
  beginAt : Z.start≤Z.fromRight x

variable {h : Nat} {W : Panel K w T t}

namespace Mates
variable (mates : U.Mates Z h x)
include mates

theorem bounds :
    Z.nominalStart≤Z.fromRight x ∧ Z.fromRight x≤U.nominalStop ∧
    U.nominalStop≤U.stop+3*g.d ∧ U.stop+3*g.d≤Z.start+3*g.d ∧
    Z.start+3*g.d≤Z.nominalStart+6*(g.d:Int) := by
  have := U.geometry
  have := Z.geometry
  have := mates.order
  have := mates.equal
  have := Int.mul_nonneg (Int.natCast_nonneg h) (Int.natCast_nonneg U.run.q)
  have := Int.mul_nonneg (Int.natCast_nonneg x) (Int.natCast_nonneg Z.run.q)
  unfold fromLeft fromRight at *
  omega

theorem close : Z.start≤U.stop+3*g.d := by
  have := mates.bounds
  have := mates.beginAt
  omega

theorem contiguous (left : U.Actual y) (right : Z.Actual y)
    (third : W.Actual y) (active : W.frame.kind≠.passive)
    (earlier : U.stop<W.stop) (later : W.stop<Z.stop) : False := by
  have := long active
  have := mates.close
  have := K.scales
  have := g.positive
  have := U.bounds
  rcases left.projected third with eq|before|after
  · subst W;omega
  · rcases third.projected right with eq|before|after
    · subst W;omega
    · omega
    have := Z.bounds
    omega
  omega

theorem crossing :
    ∃ a, U.stop≤a ∧ Z.start≤a ∧ a+h*U.run.q=U.stop+U.frame.endTrim.val ∧
      a+Z.frame.startTrim.val=Z.start+x*Z.run.q := by
  obtain ⟨_,_,_,eq,lo,hi⟩ := mates
  unfold fromLeft fromRight nominalStop nominalStart at *
  rw [←Int.natCast_mul,←Int.natCast_mul] at eq
  rw [←Int.natCast_mul] at lo hi
  exact ⟨U.stop+U.frame.endTrim.val-h*U.run.q,by omega,by omega,by omega,by omega⟩

end Mates
end Panel

namespace Group.Pair

theorem mates (pair : Pair K w B Q) (left : U.Actual y) (right : Z.Actual y)
    (e : U.run=B.run) (f : Z.run=Q.run) : U.Mates Z B.y Q.x := by
  obtain ⟨_,_,a⟩ := left
  obtain ⟨U',Z',a',b',e',f',eq,lo,hi,lo',hi'⟩ := pair.contacts a.project
  have act : U.Actual y := ⟨_,_,a⟩
  have eq1 := a'.same_run act (e'.trans e.symm)
  have eq2 := b'.same_run right (f'.trans f.symm)
  subst U'
  subst Z'
  have wide := Panel.long (U:=U) (by rw [U.bits.1,e];exact pair.send.active)
  have wide' := Panel.long (U:=Z) (by rw [Z.bits.1,f];exact pair.recv.active)
  have := K.scales
  have := g.positive
  have ord : U.stop≤Z.start := by
    rcases act.projected right with rfl|before|after
    · omega
    · exact before
    omega
  refine ⟨ord,?_,?_,eq,lo,lo'⟩
  · rw [e]
    cases pair.middle with
    | direct m => have := m.tiny;omega
    | pads m => have := m.tiny;omega
  rw [f]
  cases pair.middle with
  | direct m => have := m.tiny;omega
  | pads _ _ m => have := m.tiny;omega

end Group.Pair
end
end GSH.Mixed.Geom
