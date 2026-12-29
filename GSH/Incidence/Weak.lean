module

public import GSH.Incidence.Ordinary

@[expose] public section

/-! Weak tests under the same change of origin as ordinary ones. -/
set_option autoImplicit false
namespace GSH.Incidence
open Mixed Mixed.PacketSpec
open scoped Classical
noncomputable section

variable {A M V Aux : Type} {T : Avoider.Action A M V}
    {p : Param} {U : Beacon.Tables p} {n : Nat} {D : Beacon.Ports U n}
    {b : Nat}
open Geom Beacon
variable {d : Nat} {k j : Kind}
    {r t : Record D M V b Aux} {l z l' z' x y : Int}
open Mix.Residues
variable {δ : Int}

inductive WAt (U : Tables p) (δ : Int) : Back p → Back p → Prop where
  | single {x y : Int} (a : EqAt U δ x y) : WAt U δ (.single x) (.single y)
  | right {x y : Int} (a : EqAt U δ x y) (v Z) : WAt U δ (.right x v Z) (.right y v Z)

inductive EAt (U : Tables p) (δ : Int) : Ahead p → Ahead p → Prop where
  | single {x y : Int} (a : EqAt U δ x y) : EAt U δ (.single x) (.single y)
  | left {x y : Int} (a : EqAt U δ x y) (u) : EAt U δ (.left x u) (.left y u)

inductive ItemAt (U : Tables p) (δ : Int) : Target p → Target p → Prop where
  | first {l m x y} (a : EqAt U δ l m) (c : EqAt U δ x y) (u) :
    ItemAt U δ (.first l u x) (.first m u y)
  | last {z m x y} (a : EqAt U δ z m) (c : EqAt U δ x y) (v Z) :
    ItemAt U δ (.last z v Z x) (.last m v Z y)
  | pair {l m z w} (a : EqAt U δ l m) (c : EqAt U δ z w) (u v Z) :
    ItemAt U δ (.pair l z u v Z) (.pair m w u v Z)

namespace ItemAt
variable {i i' : Target p} {w w' : Back p} {e e' : Ahead p}

theorem past (h : ItemAt U δ i i') (g : WAt U δ w w') :
    U.past i w ↔ U.past i' w' := by
  cases h with
  | first a c u =>
    cases g with
    | single t => simp only [Tables.past,down (a.dif t) U.weak.1]
    | right => rfl
  | last a c v Z =>
    cases g with
    | single => rfl
    | right t => simp only [Tables.past,down (c.dif t) U.weak.2]
  | pair => cases g <;> rfl

theorem tests (h : ItemAt U δ i i') (g : EAt U δ e e') :
    U.tests i e ↔ U.tests i' e' := by
  cases h with
  | first a c u =>
    cases g with
    | single => rfl
    | left t => simp only [Tables.tests,down (t.dif c) U.weak.1]
  | last a c v Z =>
    cases g with
    | single t => simp only [Tables.tests,down (t.dif a) U.weak.2]
    | left => rfl
  | pair => cases g <;> rfl

theorem back (h : ItemAt U δ i i') : WAt U δ i.back i'.back := by
  cases h with
  | first a c => exact .single c
  | last a => exact .right a _ _
  | pair _ c => exact .right c _ _

theorem ahead (h : ItemAt U δ i i') : EAt U δ i.ahead i'.ahead := by
  cases h with
  | first a => exact .left a _
  | last a c => exact .single c
  | pair a => exact .left a _

theorem opening (h : ItemAt U δ i i') : EqAt U δ i.opening i'.opening := by
  cases h with
  | first a => exact a
  | last _ c => exact c
  | pair a => exact a

theorem finish (h : ItemAt U δ i i') : EqAt U δ i.finish i'.finish := by
  cases h with
  | first _ c => exact c
  | last a => exact a
  | pair _ c => exact c

theorem name (h : ItemAt U δ i i') (e : EqAt U δ x y) : U.name x i=U.name y i' := by
  cases h with
  | first a c | last a c | pair a c =>
    simp only [Tables.name,(U.unit_eq _ _).mpr (a.dif e),(U.unit_eq _ _).mpr (c.dif e)]

end ItemAt
end
end GSH.Incidence
