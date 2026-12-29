module

public import GSH.Mixed.Geom.ExteriorBounds

@[expose] public section

/-! Unilateral tests really depend on the given raw letters
alone. Their congruence when the origin moves is the phase
covariance used for ordinary alignment. -/
set_option autoImplicit false
namespace GSH.Mixed.Geom
open GSH.Avoider GSH.High GSH.Mix.Period
open scoped Classical
noncomputable section

variable {α M V D D' : Type} {L : Nat} {g : RawScale} {T : Action α M V}
  {R : Raw α g} {s : GSH.Sites.Scale} {C : Code α M}
  {A : Timeline T R s C L D} {K : Control R} {w : Word α}
  {t u v : Tape α M D g.d} {F : Run α} {p : Prior} {i j x z : Nat}

variable {a b m c e n : Nat} {v' : Word α}
namespace Bare
variable (phase : OffsetCovariant R)
include phase

theorem move (h : Bare R w a (a+n) m) (endAt : a+n≤w.length)
    (eq : Same 0 n (shift (line R.letter v') c) (shift (line R.letter w) a)) :
    Bare R v' c (c+n) m := by
  intro q f x small least aligned l hi _ lit
  let y := x-c+a
  let d : Int := (c:Int)-a
  have et : (y:Int)=(x:Int)-d := by unfold y d;omega
  have align : (y:Int)%q=(R.phase q (shift f d):Int)%q := by
    rw [phase small least,et,Int.sub_emod,aligned,←Int.sub_emod]
  apply h q (shift f d) y small (shifted_least least _) align (by unfold y;omega)
    (by unfold y;omega) (by unfold y;omega)
  intro z lo up
  unfold d at et
  have e := eq (z-a) (by omega) (by omega)
  unfold shift at *
  rw [show (a:Int)+(z-a)=z by omega] at e
  rw [←e,lit _ (by omega) (by omega)]
  congr 1
  unfold d
  omega

theorem part_iff (left : a≤b) (endAt : b≤w.length) :
    Bare R (part w a b) 0 (b-a) m ↔ Bare R w a b m := by
  have eq : Same 0 ((b-a:Nat):Int)
      (shift (line R.letter (part w a b)) 0) (shift (line R.letter w) a) := by
    intro i lo hi
    change line R.letter (part w a b) (0+i)=_
    rw [Int.zero_add]
    exact line_part _ _ _ _ i lo (by omega)
  constructor
  · intro h
    have h' : Bare R (part w a b) 0 (0+(b-a)) m := by simpa using h
    have got := move phase h' (by rw [part_length w endAt]; omega)
      (fun z l r => (eq z l r).symm)
    rwa [Nat.add_sub_of_le left] at got
  · intro h
    have h' : Bare R w a (a+(b-a)) m := by rwa [Nat.add_sub_of_le left]
    simpa using move phase h' (by omega) eq

end Bare
end
end GSH.Mixed.Geom
