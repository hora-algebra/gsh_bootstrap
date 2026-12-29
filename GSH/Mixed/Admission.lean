module

public import GSH.Mixed.Move

@[expose] public section

/-!
Assignment of a new finite state at a completed port. The
admission relation is existential in a prefix. Cap comparisons
can therefore be made with any chosen witnesses; a suffix
question itself is independent of this choice.
-/
set_option autoImplicit false
namespace GSH.Mixed.Cold

open Geom Avoider
open scoped Classical
noncomputable section
variable {α M V I D : Type} {d : Nat}
variable {q : Inquiry (Symbol α M D d) I V}

/-- Opaque geometric side conditions for a prefix, at the
current displacement. The empty genesis is always available. -/
structure Admission (α M D : Type) (d : Nat) where
  accepts : Fin (3*d+1) → Tape α M D d → Prop
  initial : ∀ i, accepts i []

namespace Admission
variable (U : Admission α M D d) (c : q.Reader)
abbrev Offset (d : Nat) := Fin (3*d+1)

def Admits (i : Offset d) (s : c.C.Prefix) :=
  ∃ p, U.accepts i p ∧ c.C.act p=s

theorem empty (i : Offset d) : U.Admits c i c.C.start :=
  ⟨[],U.initial i,rfl⟩

def restore (i : Offset d) (s : c.C.Prefix) : c.C.Prefix :=
  if U.Admits c i s then s else c.C.start

theorem chosen {i : Offset d} {s : c.C.Prefix} (ok : U.Admits c i s) :
    U.restore c i s=s := ite_eq_left ok

theorem legal (i : Offset d) (s : c.C.Prefix) : U.Admits c i (U.restore c i s) := by
  unfold restore
  split
  · assumption
  · exact U.empty c i

theorem extend {s : c.C.Prefix} {i j : Offset d} {t : Tape α M D d}
    (ok : U.Admits c i s)
    (transition : ∀ p, U.accepts i p → U.accepts j (p++t)) :
    U.Admits c j (c.C.run s t) := by
  obtain ⟨p,a,rfl⟩ := ok
  exact ⟨p++t,transition p a,(c.C.run_act p t).symm⟩

theorem witness {s : c.C.Prefix} {i : Offset d} (ok : U.Admits c i s) :
    ∃ p, U.accepts i p ∧ c.C.act p=s ∧
      ∀ x y, c.pending (c.C.run s x) y=q.pending (p++x) y ∧
        c.now (c.C.run s x)=q.now (p++x) := by
  obtain ⟨p,a,rfl⟩ := ok
  exact ⟨p,a,rfl,fun x y => ⟨c.at_later p x y,by rw [Capsule.run_act,c.now_act]⟩⟩

theorem every {s : c.C.Prefix} {p : Tape α M D d} (e : c.C.act p=s)
    (x y : Tape α M D d) :
    c.pending (c.C.run s x) y=q.pending (p++x) y := e ▸ c.at_later p x y

end Admission
end
end GSH.Mixed.Cold
