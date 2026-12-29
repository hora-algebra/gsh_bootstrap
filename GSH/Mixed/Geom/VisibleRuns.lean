module

public import GSH.Mixed.Geom.PureSweep

@[expose] public section

/-! Ordered visible lists can be fixed before choosing the
candidate. Additional tests may be arbitrary fixed predicates
of each record, including the cost test at a frozen anchor.
No record-set or occurrence identifiers are put in the tag. -/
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
variable {G : Run α} {h k d : Nat}

structure VisibleRuns (K : Control R) (w : Word α) (a : Nat)
    (west east : Run α → Prop) : Prop where
  earlier : ∀ F, LiveRun K w F → (F.hi<a ↔ west F)
  later : ∀ F, LiveRun K w F → (a<F.lo ↔ east F)

theorem RawSweep.lists (sweep : RawSweep K w s i x h)
    (lo : x≤a) (hi : a≤x+h) (no : NoPrefix K w a) :
    VisibleRuns K w a (fun F => F.hi<x) (fun F => x<F.lo) :=
  ⟨fun _ act => sweep.west act lo hi,fun _ act => sweep.east act lo hi no⟩

theorem RawSweep.extra_lists (sweep : RawSweep K w s i x h)
    (lo : x≤a) (hi : a≤x+h) (yes : F.Yes R w 0)
    (past : F.lo≤a) (next : a+2*g.d≤F.hi) :
    VisibleRuns K w a (fun G => G.hi<x) (fun G => x<G.lo ∧ G≠F) :=
  ⟨fun _ act => sweep.west act lo hi,fun _ act => sweep.extra act lo hi yes past next⟩

theorem Interior.lists (inside : Interior R w F a) :
    VisibleRuns K w a (fun G => G.Before F) (fun G => F.Before G) :=
  ⟨fun _ act => inside.west act,fun _ act => inside.east act⟩

namespace VisibleRuns
variable {β Y : Type} {west east : Run α → Prop}

def collect (source : β → Run α) (visible : Run α → Prop) (test : β → Prop)
    (project : β → Y) (raw : List β) : List Y :=
  (raw.filter (fun u => decide (visible (source u) ∧ test u))).map project

theorem identical (source : β → Run α) (left right : Run α → Prop)
    (test : β → Prop) (project : β → Y) (raw : List β)
    (all : ∀ u∈raw, LiveRun K w (source u)) (eq : ∀ F, LiveRun K w F → (left F ↔ right F)) :
    collect source left test project raw=collect source right test project raw := by
  induction raw with
  | nil => rfl
  | cons item xs ih =>
    have head := eq _ (all item List.mem_cons_self)
    have tail := ih (fun u h => all u (List.mem_cons_of_mem _ h))
    simp only [collect,List.filter_cons,head] at *
    split <;> simp only [List.map_cons,tail]

theorem frozen (layout : VisibleRuns K w a west east)
    (source : β → Run α) (left right : β → Prop) (project : β → Y)
    (raw : List β) (all : ∀ u∈raw, LiveRun K w (source u)) :
    collect source (fun F => F.hi<a) left project raw=collect source west left project raw ∧
    collect source (fun F => a<F.lo) right project raw=collect source east right project raw :=
  ⟨identical _ _ _ _ _ _ all layout.earlier,identical _ _ _ _ _ _ all layout.later⟩

end VisibleRuns
end
end GSH.Mixed.Geom
