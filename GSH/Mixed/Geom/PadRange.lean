module

public import GSH.Mixed.Geom.Saturate

@[expose] public section

/-!
Every literal pad in an arbitrary word, even with its own choice
of template and phase, forces an actual maximal support of the
same type. Both physical endpoints are aligned on this support.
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

variable {a b q : Nat} {f : Line α}

structure PadRange (R : Raw α g) (w : Word α) (a b : Nat) : Prop where
  ordered : a≤b
  inside : b≤w.length
  pad : R.pad (part w a b)

namespace PadRange
variable (range : PadRange R w a b)
include range

theorem positive : a<b := by
  have e := (R.pad_bound range.pad).1
  rw [part_length w range.inside] at e
  omega

theorem decoded (offset : OffsetCovariant R) :
    ∃ q : Nat, ∃ f : Line α, q≤g.d ∧ Least q f ∧ a+g.period*q=b ∧
      (a:Int)%q=(R.phase q f:Int)%q ∧ Same a b (line R.letter w) f := by
  obtain ⟨q,f,small,least,e⟩ := range.pad
  let k := (R.phase q f:Int)-a
  have size := congrArg List.length e
  rw [part_length w range.inside,Frame.power_length,Raw.template,cut_len] at size
  have pos := range.ordered
  have len : a+g.period*q=b := by
    rw [show (R.phase q f:Int)+q-R.phase q f=(q:Int) by omega,Int.toNat_natCast] at size
    omega
  refine ⟨q,shift f k,small,shifted_least least k,len,?_,?_⟩
  · rw [offset small least]
    unfold k
    rw [show (R.phase q f:Int)-((R.phase q f:Int)-a)=a by omega]
  · apply same_of_cut
    rw [cut_line R.letter w range.ordered range.inside,e,Raw.template,
      ←cut_power least.2.1 least.1,cut_shift]
    have z : (b:Int)=a+(g.period:Int)*q := by rw [←len,Int.natCast_add,Int.natCast_mul]
    congr 1 <;> unfold k <;> omega

theorem group (offset : OffsetCovariant R) (K : Control R) :
    ∃ B : Group α, B.Good K w ∧ B.first R=a ∧ B.last R=b ∧ B.z=1 := by
  obtain ⟨q,f,small,least,len,align,same⟩ := range.decoded offset
  have := K.scales
  have := K.margins
  have qpos : 0<q := by have := least.1;omega
  have := Nat.le_mul_of_pos_right g.period qpos
  obtain ⟨F,l,r,per,phase,yes⟩ := Run.large_interval (L:=2*K.pre)
    (by omega) range.inside small least same
  subst q f
  obtain ⟨x,hx,atX⟩ := Run.indexed yes.support l (by omega) align
  have endAt : F.pos R (x+g.period)=b := by rw [F.pos_add,←atX,len]
  have short : x+g.period≤F.count R := by
    change _≤(F.hi-F.start R)/F.q
    rw [Nat.le_div_iff_mul_le yes.positive]
    unfold Run.pos at endAt
    omega
  let B : Group α := ⟨F,x,F.count R-(x+g.period),1⟩
  refine ⟨B,⟨yes,?_⟩,atX.symm,?_,rfl⟩
  · dsimp only [B]
    rw [Nat.one_mul];omega
  · dsimp only [B,Group.last]
    rw [Nat.one_mul,endAt]

end PadRange
end
end GSH.Mixed.Geom
