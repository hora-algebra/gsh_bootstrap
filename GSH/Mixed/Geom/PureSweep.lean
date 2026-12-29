module

public import GSH.Mixed.Geom.Sweep

@[expose] public section

/-! In a positive sweep the only possible unresolved support
is the named long phase itself. At a near extra placement its
right margin and the preceding key suffice for the same claim. -/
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

def Interior (R : Raw α g) (w : Word α) (F : Run α) (a : Nat) :=
  F.Yes R w 0 ∧ F.lo+2*g.d≤a ∧ a+2*g.d≤F.hi

namespace Interior
variable (frame : Interior R w F a)
include frame

theorem side (act : LiveRun K w G) :
    (G.hi<a ∧ G.Before F) ∨ (a<G.lo ∧ F.Before G) ∨ G=F := by
  obtain ⟨yes,lo,hi⟩ := frame
  have := act.length
  have := K.scales
  by_cases early : G.hi<a
  · refine Or.inl ⟨early,?_⟩
    unfold Run.Before
    apply Nat.lt_of_not_ge
    intro after
    have same := act.1.unique yes (by omega)
    subst G
    omega
  by_cases late : a<G.lo
  · exact Or.inr (Or.inl ⟨late,by unfold Run.Before;omega⟩)
  exact Or.inr (Or.inr (act.1.unique yes (by omega)))

theorem west (act : LiveRun K w G) : G.hi<a ↔ G.Before F := by
  have := act.length
  have := K.scales
  have := g.positive
  have := frame.2
  rcases frame.side act with earlier|later|same
  · exact iff_of_true earlier.1 earlier.2
  · unfold Run.Before at *;omega
  subst G
  unfold Run.Before
  omega

theorem east (act : LiveRun K w G) : a<G.lo ↔ F.Before G := by
  have := act.length
  have := K.scales
  have := g.positive
  have := frame.2
  rcases frame.side act with earlier|later|same
  · unfold Run.Before at *;omega
  · exact iff_of_true later.1 later.2
  subst G
  unfold Run.Before
  omega

end Interior

theorem RawSweep.extra (sweep : RawSweep K w s i x h) (act : LiveRun K w G)
    (lo : x≤a) (hi : a≤x+h) (yes : F.Yes R w 0)
    (past : F.lo≤a) (next : a+2*g.d≤F.hi) :
    a<G.lo ↔ x<G.lo ∧ G≠F := by
  constructor
  · intro late
    exact ⟨by omega,fun same => by subst G;omega⟩
  rintro ⟨after,ne⟩
  have := act.length
  have := sweep.after_key act (by omega)
  exact Nat.lt_of_not_ge (fun atA => ne (act.1.unique yes (by omega)))

end
end GSH.Mixed.Geom
