module

public import GSH.Mixed.Geom.RoleKey
public import GSH.Boundary.Reduce

@[expose] public section

/-! Simultaneous active central supports have identical exit
trims. Their left ends and lengths need not agree. -/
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

open GSH.Boundary
variable {a' b' : Nat}

namespace Crossing
variable (one : Crossing P U a b) (two : Crossing P U' a' b')
    (same : Slide R w w' b b')
    (kind : U.frame.kind=U'.frame.kind)
    (trim : K.trim (U.run.count R)=K.trim (U'.run.count R))


include one

theorem later (atU : U.At y l r) (G : Run α) :
    G∈r ↔ G.Yes R w (2*K.pre) ∧ b+0<G.lo := by
  rw [Control.later_iff atU.split,Run.Before]
  have := one.central.exposed.before
  have := one.central.exposed.order
  refine and_congr_right fun yes => ⟨fun order => ?_,fun _ => by omega⟩
  apply Nat.lt_of_not_ge
  intro early
  have := K.wide
  have := g.positive
  have := one.central.far
  have := Nat.le_mul_of_pos_right (40*K.C) U.ok.run.positive
  have := K.margins
  have := yes.extent (by omega)
  have eq := U.ok.run.unique yes (by omega)
  rw [eq] at order
  omega

theorem trim_none (no : U.frame.kind.right=false) :
    U.frame.endTrim.val=(U.run.count R-U.run.short R w)*U.run.q := by
  have active := one.central.active
  rw [Panel.frame,U.ok.frame_trims.2,U.ok.good.v_default no,U.ok.good.active_chosen active]
  rfl

include two same

theorem endpoint :
    U.nominalStop+K.coord w' b'=U'.nominalStop+K.coord w b := by
  have := (edgeOf same one two).stop
  have := one.crosses.destination
  have := two.crosses.destination
  omega

include kind trim

theorem trims : U.frame.endTrim=U'.frame.endTrim := by
  have e := edgeOf same one two
  have := K.wide
  have missing := e.missing U.ok.run (by omega) U'.ok.run
  apply Fin.ext
  cases yes : U.frame.kind.right with
  | true =>
    rw [trimOf yes,trimOf (U:=U') (by rwa [←kind]),trim,missing,e.period]
  | false =>
    rw [one.trim_none yes,two.trim_none (by rwa [←kind]),missing,e.period]

theorem stop_eq : U.stop+K.coord w' b'=U'.stop+K.coord w b := by
  have endAt := one.endpoint two same
  unfold Panel.nominalStop at endAt
  rw [one.trims two same kind trim] at endAt
  omega

theorem date_eq : U.date+b'=U'.date+b := by
  have e := U.leave
  rw [one.trims two same kind trim] at e
  have := U'.leave
  have := (edgeOf same one two).stop
  omega

end Crossing
end
end GSH.Mixed.Geom

