module

public import GSH.LowPulse.Watch

@[expose] public section

/-!
The exposed two-stage tuple system. The active stage sees
only its own coordinate block. This remains true if every
digit of every other module is changed.
-/
set_option autoImplicit false
namespace GSH.LowPulse
open Stages Pack
variable {s k c : Nat} {δ : Int} {E : Fin s → Type} {h : Common E δ k}
    {i : Fin s} {D : Type} {d : Domain s δ} {p : Part}

namespace Ready
variable {D : Demand 2} {E : Fin 2 → Type} (a : Ready E D δ k c)
noncomputable section

abbrev P := a.tower.p
abbrev T := a.tower.T
abbrev X := a.tower.X
abbrev A := (a.P 0).T
abbrev F := (a.P 1).T
abbrev Z := Fin (a.watches 0).len
abbrev R := a.tower.report
abbrev V := Vec (a.P 0).I

def onA (t : a.A) : a.T := ⟨0,t⟩
def onF (t : a.F) : a.T := ⟨1,t⟩

def parse (z : a.V) := (a.watches 0).pre z
def announce (t : a.A) := (a.watches 0).showAt t
def bits (t : a.A) := (a.watches 0).code t

theorem visible {t : a.A} {x y : a.X}
    (l : a.R.L (a.onA t) x) (r : a.R.R (a.onA t) y) :
    a.parse (block (valSum x y) 0)=a.announce t :=
  (a.watches 0).agree l.1 r.1

theorem foreign {t : a.F} {x : a.X} (l : a.R.L (a.onF t) x) :
    ∀ j, block x 0 j=0 := fun j => a.R.foreign l ⟨0,j⟩ (by change (0 : Fin 2)≠1; decide)

theorem changed {t u : a.A} {x y : a.X} {z : a.V} (different : t≠u)
    (l : a.R.L (a.onA t) x) (r : a.R.R (a.onA u) y)
    (d : ∀ j, Close ((a.P 0).base.B j) δ (block x 0 j+block y 0 j) (z j)) :
    a.parse z=some (a.R.label 0 t,a.R.label 0 u) :=
  (a.watches 0).cross different l.1 r.1 d

theorem separated {t u : a.A} (different : t≠u) :
    2*(a.watches 0).len≤9*Count.diff (a.bits t) (a.bits u) :=
  (a.watches 0).apart different

theorem split (t : a.T) : (∃ v, t=a.onA v) ∨ (∃ v, t=a.onF v) := by
  rcases t with ⟨i,t⟩
  have e : i=0 ∨ i=1 := by omega
  rcases e with h|h
  · subst i;exact Or.inl ⟨_,rfl⟩
  · subst i;exact Or.inr ⟨_,rfl⟩

end
end Ready
end GSH.LowPulse

