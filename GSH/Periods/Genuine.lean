module

public import GSH.Periods.Phase

@[expose] public section

/-! Equivalence between a successful arithmetic probe of
the phase and an actual clean run with its first break. -/
set_option autoImplicit false
namespace GSH.Periods
open Mixed Mixed.Cold Mixed.Geom Mixed.Geom.Tape Mixed.PacketSpec Avoider Recall
open scoped Classical
noncomputable section
variable {A M V Y H E : Type} {T : Action A M V} {p : Param}
    {s : GSH.Sites.Scale} {g : RawScale} {R : Raw A g} {C : Code A M}
    {d L i j q r k z n : Nat} {F : Almanac T R s C L Y}
    {K : Dispatch.Service T p} {P : Pinning.Config E K.n K.τ}
    {S : Dispatch.Station K P} {t u : Tape A M Y g.d}
    {x y e : Int}
variable {b a : Nat}
open Survey Mix.Period
variable {X : Type} {f f' : High.Line A} {j' b' q' r' len cap : Nat} {m : Int}

theorem recovered (v : Broken T R t j r q f) (fit : q≤n) :
    phase T R t r q n=High.shift f r := by
  have := v.positive
  have := v.long
  apply one_at (l:=-(q:Int)) v.run.least.1 (cycle q _) (v.run.least.2.1.translate r) (r:=0) (by omega)
  intro x l h
  let u := (r+x:Int).toNat
  have e : (u:Int)=r+x := Int.toNat_of_nonneg (by omega)
  have k := phase_end (T:=T) (R:=R) (t:=t) (i:=u) (r:=r) fit (by omega) (by omega)
  rw [v.run.read _ (by omega) (by omega),show (u-r:Int)=x by omega,e] at k
  exact k

theorem genuine (dep : Departure T R t i b q r) (small : q≤g.d) (fit : q≤n)
    (least : Least q (phase T R t r q n)) :
    Broken T R t (i+b) r q (High.shift (phase T R t r q n) (-r)) := by
  have pos : 0<q := Int.ofNat_lt.mp least.1
  have rea (u : Nat) (a : i+b≤u) (h : u<r) :
      Tape.observed T R t u=(High.shift (phase T R t r q n) (-(r:Int)) u,none) := by
    apply Prod.ext
    · unfold High.shift
      rw [show -(r:Int)+u=(u-r:Int) by omega]
      exact (phase_eq dep pos fit a h).symm
    exact dep.unmarked _ a h
  refine ⟨⟨shifted_least least _,small,rea⟩,dep.size,?_⟩
  have k := dep.size
  intro h
  apply dep.endAt
  rw [h,rea _ (by omega) (by omega)]
  have turn := (shifted_least least (-(r:Int))).2.1 ((r-q:Nat):Int)
  rw [←Int.natCast_add,Nat.sub_add_cancel (by omega)] at turn
  rw [turn]

end
end GSH.Periods
