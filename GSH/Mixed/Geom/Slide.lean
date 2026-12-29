module

public import GSH.Mixed.Geom.RunMove

@[expose] public section

/-! Exact raw suffix agreement at different absolute cuts.
No data from an unknown prefix is needed for the strict
suffix supports themselves. -/
set_option autoImplicit false
namespace GSH.Mixed.Geom
open GSH.Avoider GSH.High GSH.Mix.Period
open scoped Classical
noncomputable section

variable {α M V D D' : Type} {L : Nat} {g : RawScale} {T : Action α M V}
  {R : Raw α g} {s : GSH.Sites.Scale} {C : Code α M}
  {A : Timeline T R s C L D} {K : Control R} {w : Word α}
  {t : Tape α M D g.d} {F : Run α} {p : Prior} {i j x z : Nat}

open Tape
variable {l m r : List (Run α)} {y : Run α → Prior → D}
  {U Z : Panel K w T t} {a b c n n₂ : Nat}
  {B Q X : Group α} {q : List (Group α)}

variable {G H : Run α} {d k : Nat} {w' w'' : Word α} {y' : Run α → Prior → D}
variable {P : Pins K} {e : Nat} {l' r' : List (Run α)}

structure Slide (R : Raw α g) (w w' : Word α) (a b : Nat) : Prop where
  cov : OffsetCovariant R
  first : a≤w.length
  second : b≤w'.length
  same : w.drop a=w'.drop b

namespace Slide
variable (u : Slide R w w' a b)
include u

theorem symm : Slide R w' w b a := ⟨u.cov,u.second,u.first,u.same.symm⟩

theorem extent : w.length+b=w'.length+a := by
  have := u.first
  have := u.second
  have eq := congrArg List.length u.same
  rw [List.length_drop,List.length_drop] at eq
  omega

theorem raw {i j x z : Nat} (lo : a≤i) (_hi : a≤j)
    (first : i+b=x+a) (second : j+b=z+a) : part w i j=part w' x z := by
  unfold part
  rw [←show (w.drop a).drop (i-a)=w.drop i by rw [List.drop_drop,Nat.add_sub_of_le lo],
    u.same,List.drop_drop,show b+(i-a)=x by omega, show j-i=z-x by omega]

theorem letter {i j : Int} (lo : a≤i) (place : i+b=j+a) :
    line R.letter w i=line R.letter w' j := by
  have q := congrArg (fun v => v[i.toNat-a]?) u.same
  rw [List.getElem?_drop,List.getElem?_drop,Nat.add_sub_of_le (by omega),
    show b+(i.toNat-a)=j.toNat by omega] at q
  unfold line
  rw [q]

theorem move (pair : Twin a b F G) (yes : F.Yes R w L)
    (visible : a<F.lo) : G.Yes R w' L := by
  have := pair.left
  have := pair.right
  have := yes.support.left
  have := yes.support.right
  have := u.extent
  refine ⟨⟨by omega,by omega,by rw [←pair.period];exact yes.small,
    by rw [pair.phase,←pair.period];exact shifted_least yes.support.primitive _,?_,?_,?_⟩,?_⟩
  · intro i lo hi
    rw [pair.phase]
    change _=F.f ((a:Int)-b+i)
    rw [←u.letter (i:=(a:Int)-b+i) (by omega) (by omega),yes.support.letters _ (by omega) (by omega)]
  · intro _ eq
    apply yes.support.begins (by omega)
    rw [u.letter (j:=(G.lo:Int)-1) (by omega) (by omega),eq,pair.phase]
    unfold shift
    congr 1
    omega
  · intro inside eq
    apply yes.support.ends (by omega)
    rw [u.letter (j:=(G.hi:Int)) (by omega) (by omega),eq,pair.phase]
    unfold shift
    congr 1
    omega
  rw [←pair.count u.cov yes,←pair.period]
  exact yes.2

theorem moves (yes : F.Yes R w L) (visible : a<F.lo) :
    ∃ G, Twin a b F G ∧ G.Yes R w' L ∧ b<G.lo := by
  have := yes.support.left
  let G : Run α := ⟨F.lo-a+b,F.hi-a+b,F.q,shift F.f ((a:Int)-b)⟩
  have pair : Twin a b F G :=
    ⟨by unfold G;dsimp only;omega,by unfold G;dsimp only;omega,rfl,rfl⟩
  exact ⟨G,pair,u.move pair yes visible,by have := pair.left;omega⟩

omit u in
theorem dropped (cov : OffsetCovariant R) (w : Word α) (live : a≤w.length) :
    Slide R w (w.drop a) a 0 := ⟨cov,live,Nat.zero_le _,by rw [List.drop_zero]⟩

end Slide
end
end GSH.Mixed.Geom
