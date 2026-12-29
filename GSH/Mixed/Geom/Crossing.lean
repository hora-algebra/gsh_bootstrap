module

public import GSH.Mixed.Geom.BothStrips

@[expose] public section

/-!
If high arms meet without pads, a power may cross the unaligned
seam. Combining the two true ages still bounds that power
strictly below a turn. -/
set_option autoImplicit false
namespace GSH.Mixed.Geom
open GSH.Avoider GSH.High GSH.Mix.Period
open scoped Classical
noncomputable section

variable {α M V D D' : Type} {L : Nat} {g : RawScale} {T : Action α M V}
  {R : Raw α g} {s : GSH.Sites.Scale} {C : Code α M}
  {A : Timeline T R s C L D} {K : Control R} {w : Word α}
  {t u v : Tape α M D g.d} {F : Run α} {p : Prior} {i j x z : Nat}

variable {a : Nat} {B : Group α}

theorem Incoming.before (inc : Incoming K w a) (yes : F.Yes R w (2*K.pre)) (hi : a≤F.hi) :
    a<F.pos R (2*g.base) := by
  have := K.margins
  have := K.scales
  have := g.positive
  have := yes.offset
  have := Nat.le_mul_of_pos_right (2*g.base) yes.positive
  cases inc with
  | @ordinary s i align key left right =>
    have cannot : i<F.lo := Nat.lt_of_not_ge (fun lo => yes.no_key align lo (by omega) key)
    unfold Run.pos
    omega
  | @shifted G matched left right small =>
    by_cases full : F.lo+2*g.d≤a
    · rw [yes.unique matched (by omega)]
      exact small
    · unfold Run.pos
      omega

theorem Outgoing.after (out : Outgoing K w a) (yes : F.Yes R w (2*K.pre))
    (lo : F.lo≤a) (before : a<F.pos R (2*g.base)) :
    F.count R<1505*g.base := by
  have := K.scales
  have := K.wide
  have := g.positive
  have := yes.inner (by omega)
  have later : F.pos R (2*g.base)+1502*g.base*F.q<F.pos R (1505*g.base) := by
    rw [←F.pos_add]
    exact yes.pos_strict (by omega)
  cases out with
  | @ordinary m n guard margin size =>
    apply Nat.lt_of_not_ge
    intro huge
    have early : F.pos R (1505*g.base) ≤ F.stop R := Run.pos_mono huge
    let p : Prior := ⟨a,none⟩
    have atMost : F.entry R p ≤ 2*g.base := yes.entry_le.mpr (Nat.le_of_lt before)
    have ceil := yes.ceiling (p:=p) lo
    change F.input R p<a+F.q at ceil
    have := Nat.mul_le_mul_left m yes.small
    have := yes.small
    apply guard.aligned yes (by omega) (i:=F.entry R p) (by omega)
      (yes.out_le_input (p:=p))
    rw [F.pos_add]
    unfold Run.input at ceil
    omega
  | short absent =>
    have := absent.excludes yes lo
    have := K.margins
    have := Nat.mul_le_mul_right F.q (show 40*K.C≤1502*g.base by omega)
    exact Nat.lt_of_not_ge (fun large =>
      Nat.not_le_of_gt (show F.stop R<F.pos R (1505*g.base) by omega) (Run.pos_mono large))
  | @extra G same lend long short =>
    have endAt : F.hi<a+1502*g.base*F.q := by
      by_cases full : a+2*g.d≤F.hi
      · have b : G.Yes R w 0 := ⟨same,Nat.zero_le _⟩
        have eq := yes.unique b (by omega)
        subst G
        exact short
      · have := Nat.le_mul_of_pos_right (1502*g.base) yes.positive
        omega
    exact Nat.lt_of_not_ge (fun large =>
      Nat.not_le_of_gt (show F.stop R<F.pos R (1505*g.base) by omega) (Run.pos_mono large))

theorem across (inc : Incoming K w a) (out : Outgoing K w a)
    (yes : F.Yes R w (2*K.pre)) (lo : F.start R≤a) (hi : a≤F.stop R) :
    F.count R<g.period := by
  have left := Nat.le_trans yes.offset.1 lo
  have right := Nat.le_trans hi (yes.inner (by have := K.wide;have := g.positive;omega)).1
  have := out.after yes left (inc.before yes right)
  have := K.scales
  omega

end
end GSH.Mixed.Geom
