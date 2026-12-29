module

public import GSH.Mixed.Aim

@[expose] public section

/-!
Finite content of a settled opening and the numerical map
it carries at the first counting site. A recalled appointment
keeps the age at installation and its actual remaining count.
-/
set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Geom.Tape Avoider GSH.Recall
open scoped Classical
noncomputable section
variable {α β M D V : Type} {d L : Nat} {g : RawScale} {s : GSH.Sites.Scale}

open GSH.Pay (Goal Limits Offer)
variable {P Q : Line} {i j k a q r m δ : Nat} {t : Tape α M D d}

open GSH.Mixed.PacketSpec
variable {p : Param} {T : Action α M V}


inductive Mandate (p : Param) (M V : Type) where
  | high (action : HAction p M V) (goal : Goal)
  | low (plan : LowPlan p M V) (age : Nat) (goal : Goal)

namespace Mandate

def aim : Mandate p M V → Aim
  | .high _ g => ⟨g,none⟩
  | .low _ age g => ⟨g,some (p.L.d-age)⟩

def history : Mandate p M V → Replacement p
  | .high a _ => a.history
  | .low a _ _ => a.history

def mode : Mandate p M V → Pay.Mode
  | .high a (.orbit _) => .orbitH a.post.age
  | .high _ _ => .generalH
  | .low _ age (.orbit n) => .orbitV (age+n)
  | .low _ _ (.general ..) => .generalV
  | .low _ _ .terminal => .terminalV

def valid : Mandate p M V → Prop
  | .high _ .terminal => False
  | _ => True

theorem terminal {m : Mandate p M V} (v : m.valid) :
    m.mode=Pay.Mode.terminalV ↔ m.aim.Ends := by
  cases m with
  | high a g => cases g <;> simp_all [mode,aim,Aim.Ends,valid]
  | low a j g => cases g <;> simp [mode,aim,Aim.Ends]

end Mandate

structure Ticket (p : Param) (M V : Type) where
  plan : Mandate p M V
  price : M → V

