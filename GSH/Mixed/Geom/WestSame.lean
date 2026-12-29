module

public import GSH.Mixed.Geom.WestOverlap

@[expose] public section

/-! Even if the central status changes, all left syntax before
the new header, the incoming trim, and the initial raw coordinate
are determined by the shifted west test. -/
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

variable {p' : Prior} {F' G' : Run α} {t' : Tape α M D g.d}
  {A' : Timeline T R s C L D} {U' : Panel K w' T t'} {z' : Nat}


theorem Shifted.same_panel (one : Shifted P w a U.run) (two : Shifted P w' a U'.run)
    (source : U.Actual y) (target : U'.Actual y') (sight : WestSight K w a)
    (frag : Fragment R w w' 0 a) (data : WestData K w a y y') :
    U.prior=U'.prior ∧ U.first=U'.first ∧ U.left=U'.left ∧
      U.frame.startTrim=U'.frame.startTrim := by
  obtain ⟨l,r,here⟩ := source
  obtain ⟨l',r',there⟩ := target
  have eq := (one.list_eq here).trans ((frag.closed K).trans (two.list_eq there).symm)
  subst l'
  obtain ⟨prior,same⟩ := sight.earlier frag data here.before
    (fun F mem => ((K.closed_mem w a).mp ((one.list_eq here) ▸ mem)).2) T
  have parents := here.fromPrior.trans (prior.trans there.fromPrior.symm)
  have start := one.head_start two frag
  have per := (one.head_common two frag).2.1
  have first : U.first=U'.first := by
    unfold Panel.first Run.input Run.pos Run.entry
    rw [parents,start,per]
  refine ⟨parents,first,?_,?_⟩
  · have e : U.left=K.stream w T y .first l++plain (part w U.prior.out U.first) := by
      rw [here.preceding,Control.before,Control.interval,Panel.first,here.fromPrior]
    have e' : U'.left=K.stream w' T y' .first l++plain (part w' U'.prior.out U'.first) := by
      rw [there.preceding,Control.before,Control.interval,Panel.first,there.fromPrior]
    have early : U.first≤a := by
      have := U.enter
      have := one.past
      have := U.frame.startTrim.isLt
      omega
    rw [e,e',same,frag.raw (j:=U.first) (Nat.zero_le _) U.ok.early.1 early,parents,first]
  · apply Fin.ext
    have := U.enter
    have := U'.enter
    omega

end
end GSH.Mixed.Geom

namespace GSH.Boundary
open Mixed Mixed.Geom Avoider
variable {α M V D : Type} {g : RawScale} {T : Action α M V}
  {R : Raw α g} {K : Control R} {P : Pins K} {w w' : Word α}
  {t t' : Tape α M D g.d} {U : Panel K w T t} {U' : Panel K w' T t'}
  {y y' : Run α → Prior → D} {a b b' : Nat}

theorem Occupies.same_left (one : Occupies P y U a b) (two : Occupies P y' U' a b')
    (sight : WestSight K w a) (frag : Fragment R w w' 0 a) (data : WestData K w a y y') :
    U.left=U'.left ∧ U.frame.startTrim=U'.frame.startTrim :=
  (one.motion.same_panel two.motion one.actual two.actual sight frag data).2.2

end GSH.Boundary
