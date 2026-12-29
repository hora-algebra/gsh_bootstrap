module

public import GSH.Mixed.Geom.RoleKnown

@[expose] public section

/-! An arbitrarily long declaration occupies at most 140 clock
units. This includes declarations ending after a nearby stopping
gap, with the clock held fixed after that gap. -/
set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Geom.Tape Avoider GSH.Recall GSH.Incidence GSH.Mixed.PacketSpec
open scoped Classical
noncomputable section

variable {α M V Aux : Type} {p : Param} {U : GSH.Beacon.Tables p} {n b L : Nat}
  {D : GSH.Beacon.Ports U n} {g : RawScale} {T : Action α M V}
  {R : Raw α g} {s : GSH.Sites.Scale} {C : Code α M}
  {F : Almanac T R s C L (Record D M V b Aux)}
  {a a' c c' z z' : PortRef α M V D b Aux g.d}
  {t u v w l r : Incidence.Program α M V D b Aux g.d}
  {x y i j k q h₀ d i' j' : Nat}

open GSH.Dispatch
variable {E : Type} {K : Dispatch.Service T p}
    {P : Pinning.Config E K.n K.τ}
    {S : Station K P} {I : Type} {num step : Int}
    {reg : Pilot.Registry I num S.F.N}


theorem no_sites {P : Line} (δ : Nat) (empty : ∀ k, i≤k → k<j → k<P.bound → ¬P.site k) :
    P.clock δ j≤P.clock δ i+40*δ := by
  by_cases late : i≤j
  · by_cases fits : j≤P.pick i
    · exact Nat.le_trans (P.ordered δ fits) (P.wait_cost δ i)
    have none : P.bound≤P.pick i := by
      apply Nat.le_of_not_gt
      intro live
      have ok : IsFirst P.site P.bound i (P.pick i) := search _ _ _
      have := ok.lower
      exact empty _ (by omega) (by omega) live (ok.yes live)
    induction late with
    | refl => omega
    | @step j le ih =>
      have l : i≤j := le
      have no : P.bound≤P.pick j := Nat.le_trans none (search_mono _ _ l)
      have eq : P.tick δ j=0 := ite_eq_right (fun e => Nat.not_lt_of_ge no e.1)
      rw [Line.clock_succ,eq,Nat.add_zero]
      by_cases ge : j≤P.pick i
      · exact Nat.le_trans (P.ordered δ ge) (P.wait_cost δ i)
      exact ih (fun k l₁ l₂ => empty k l₁ (by omega)) ge
  have := P.ordered δ (show j≤i by omega)
  omega

namespace PortRef.Known

theorem span (wf : WellFormed L t) (known : a.Known L t)
    (F : Almanac T R s C L (Record D M V b Aux)) :
    (F.line t).clock s.δ a.output ≤ (F.line t).clock s.δ a.input+140*s.δ := by
  have one := (F.line t).at_most s.δ (known.halt F.space).1
  have two : (F.line t).clock s.δ a.output≤(F.line t).clock s.δ (a.haltAt s)+40*s.δ :=
    no_sites _ (fun _ l r _ => Almanac.deep_empty wf known l (Nat.le_of_lt r))
  have : a.haltAt s≤a.input+100*s.δ := Nat.sub_le .. 
  omega

end PortRef.Known

namespace Late
variable (h : Late F t u x y)
include h

theorem price (old : a.Known L t) :
    (F.line t).clock s.δ a.output ≤ (F.line t).clock s.δ x +
       (a.input-x)+140*s.δ := by
  have := old.span h.old F
  rcases Nat.le_total x a.input with le|le
  · have := (F.line t).at_most s.δ le;omega
  have := (F.line t).ordered s.δ le;omega

theorem approach (old : a.Known L t) (site : (F.line t).site q) (early : q≤a.output) :
    q≤a.input+100*s.δ := by
  have lo := Nat.lt_of_not_ge (fun late => Almanac.deep_empty (F:=F) h.old old late early site)
  have : a.haltAt s≤a.input+100*s.δ := Nat.sub_le .. 
  omega

theorem paid (old : a.Known L t)
    (far : (F.line t).clock s.δ x+400*s.δ≤(F.line t).clock s.δ a.output) :
    x+260*s.δ≤a.input := by have := F.space.facts;have := h.price old;omega

theorem paid_site (old : a.Known L t) (site : (F.line t).site q) (early : q≤a.output)
    (far : x+400*s.δ≤q) : x+260*s.δ≤a.input := by
  have := h.approach old site early
  omega

end Late

end
end GSH.Mixed.Cold
