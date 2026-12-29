module

public import GSH.Mixed.Model

@[expose] public section

/-!
Read a single marked location. An inquiry checks only payments
geometrically due at that location. The global election is
recovered by ordering the prefix markers in the page.
-/
set_option autoImplicit false
namespace GSH.Mixed.Hot
open GSH.Pay GSH.Avoider GSH.Mixed.Cold
open scoped Classical
noncomputable section

abbrev Seat (α M D P U K : Type) (d : Nat) := Cursor K (State α M D P U d)

variable {α M V D P U I K J Q : Type} {d : Nat}
variable {F : Rules α M D P U I K V d}

/-- The clock indexes all locations, even if ineligible.
A page with no remaining ordered symbols has no closing charge.
The local origin handed on at a successful application can
include observations of geometry and of earlier raw cells. -/
structure Desk (F : Rules α M D P U I K V d) (Q J : Type) where
  init : Q
  time : State α M D P U d → Nat → Nat
  order : ∀ s n m, n<m → time s n<time s m
  address : ∀ ⦃s i⦄, (F.board s).valid i →
    (F.board s).E.hits i=time s ((F.page s).pos i)
  fields : Seat α M D P U K d → Nat → J
  origin : Seat α M D P U K d → I → GSH.Pay.Answer K U → Q

namespace Desk
variable (B : Desk F Q J) (T : Action α M V)
variable {s : State α M D P U d} {a : GSH.Pay.Tape K} {i : I} {v : GSH.Pay.Answer K U}

def focus (m : Seat α M D P U K d) (n : Nat) :=
  first F.limits m.tape ((F.board m.state).focus (B.time m.state n)).queue

def event (m : Seat α M D P U K d) (n : Nat) (last : Bool)
    (o : Option (I × GSH.Pay.Answer K U)) : Stroke Q J V :=
  match o with
  | none => ⟨none,B.fields m n,if last then (F.page m.state).closing else T.zero⟩
  | some (j,w) => ⟨if (F.page m.state).ends j then none else some (B.origin m j w),
                  B.fields m n,(F.page m.state).correction j⟩

def site (m : Seat α M D P U K d) (n : Nat) (last : Bool) :=
  B.event T m n last (B.focus m n)

theorem hit (yes : F.localChoice s a=some (i,v)) :
    B.focus ⟨s,a⟩ ((F.page s).pos i)=some (i,v) := by
  have eq := (F.board s).actual_site yes
  rw [B.address (F.local_valid yes)] at eq
  exact eq

theorem earlier (yes : F.localChoice s a=some (i,v)) {n : Nat}
    (lt : n<(F.page s).pos i) : B.focus ⟨s,a⟩ n=none :=
  (F.board s).no_earlier yes (by rw [B.address (F.local_valid yes)]; exact B.order _ _ _ lt)

theorem miss (no : F.localChoice s a=none) (n : Nat) : B.focus ⟨s,a⟩ n=none :=
  (F.board s).absent no _

theorem span (win : F.localChoice s a=some (i,v)) :
    (Wire.bare (F.frontCut s i)).length=(F.page s).pos i := by
  rw [Wire.bare_length,F.inside win,List.length_take,Nat.min_eq_left (F.pos (F.local_valid win)).2]

end Desk
end
end GSH.Mixed.Hot
