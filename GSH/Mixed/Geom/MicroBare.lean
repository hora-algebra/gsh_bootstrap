module

public import GSH.Mixed.Geom.Contacts

@[expose] public section

/-! Literal protected strips: any sufficiently long absence
of the microscopic marker would force a forbidden raw power.
No dependence on the angular tags enters this argument. -/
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
variable {U₀ Z₀ : Panel K w T A.text} {θ : Nat}

open GSH.Mix.Microscopic GSH.Mix.Runs
variable {d h k : Nat} {B₀ : GSH.Orbit.Lamp α} {τ : Int}

theorem Bare.no_low (bare : Bare R w b n₂ k) (beginAt : b≤i) (endAt : j≤n₂)
    (live : n₂≤w.length) (room : i+k*g.d+3*g.d≤j) :
    ¬ Low g.d i j (line R.letter w) := by
  rintro ⟨p,f,pos,short,period,agree⟩
  obtain ⟨q,limit,least⟩ := least_below (p:=p.toNat) (by omega)
    (h:=f) (by rw [Int.toNat_of_nonneg (by omega)];exact period)
  obtain ⟨F,start,stop,per,phase,source⟩ :=
    Run.maximal (R:=R) (by omega) (by omega) (by omega) least agree
  have := g.positive
  have yes := Run.support_size source (L:=1) (by omega)
  have := bare.overlap yes (by omega)
  omega

theorem Straight.move_low (fixed : Straight K w b n₂) (text : t=K.project w T y)
    (beginAt : b≤i) (endAt : j≤n₂)
    (low : Low g.d (K.coord w i) (K.coord w j) (line R.letter (letters t))) :
    Low g.d i j (line R.letter w) := by
  obtain ⟨q,f,pos,short,per,eq⟩ := low
  refine ⟨q,shift f ((K.coord w b:Int)-b),pos,short,per.translate _,?_⟩
  intro z left right
  have x := fixed.fix i beginAt (by omega)
  have e := fixed.fix j (by omega) endAt
  have y' := fixed.fix z.toNat (by omega) (by omega)
  have rd := fixed.read text (x:=z.toNat) (by omega) (by omega)
  rw [show z=(z.toNat:Int) by omega,←rd.2,eq _ (by omega) (by omega)]
  unfold shift
  congr 1
  omega

theorem Straight.far (fixed : Straight K w b n₂) (text : t=K.project w T y)
    (bare : Bare R w b n₂ k) (room : b+k*g.d+20*g.d≤n₂) :
    ¬ Low g.d ((K.coord w b:Int)+2*g.d) ((K.coord w n₂:Int)-6*g.d)
      (line R.letter (letters t)) := by
  intro low
  refine bare.no_low (i:=b+2*g.d) (j:=n₂-6*g.d) (by omega) (by omega)
    fixed.live (by omega) (fixed.move_low text (by omega) (by omega) ?_)
  have := fixed.fix (b+2*g.d) (by omega) (by omega)
  have := fixed.fix (n₂-6*g.d) (by omega) (by omega)
  have := fixed.fix n₂ (by omega) (by omega)
  exact restrict low (by omega) (by omega)

end
end GSH.Mixed.Geom
