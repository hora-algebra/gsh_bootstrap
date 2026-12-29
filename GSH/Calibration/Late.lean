module

public import GSH.Calibration.Order

@[expose] public section

/-!
Dependent form of the observer calibration. All choices made
on the projected agenda are prior to the low reporting width.
-/
set_option autoImplicit false
namespace GSH.Fixture
noncomputable section
open Classical Mixed Mixed.PacketSpec Setup Dispatch Necklaces Terminal
variable {A M V J H E X Y : Type} {T : Avoider.Action A M V} {p : Param}
    {U : Beacon.Tables p} {n : Nat} {D : Beacon.Ports U n}
    {K : Service T p} {c : Nat}
    {G : Pinning.Config E K.n K.τ} {S : Station K G}
    {L : Orbit.Lamp A} {a : Orbit.Factors L} {clock : Clock D a}
    {C : Equipment S D L.Q} {π : CountClock.Plan J H S.tag}
    {d z reach Ys width margin x y m : Int}

variable {e : Line C a} {k : First e} {r : Level k}
    {i : Int} {b j : Nat}

open CountClock
variable {q u v : Int} {N : r.System Y c}
    {l l' w : N.Arm} {src : N.Sender} {tgt : N.Receiver}
    {α : k.Opening} {β : k.Closing} {γ : k.Label}
    {Aux : Type}

variable {s : GSH.Sites.Scale} {ρ : Pitch r.plan}
    {δ : Int} {F : Geom.Run A} {P : Area k} {reserve : Nat} {letter : A}
    {witness : Defaults D M V}

open Mixed.Cold
variable {B₁ B₂ : Geom.Group A} {F₁ F₂ : Geom.Run A}
    {p₁ p₂ : Geom.Prior} {a₁ a₂ : Nat} {w₁ w₂ : Word A}

local notation "R₀" => P.chart N reserve letter
local notation "K₀" => P.control N reserve letter

variable {State : Type} {cycle : Cold.Cycle State} {π₀ keep : Nat}
    {budget : Cold.Budget cycle e.early.d.toNat P.τ keep}

namespace Calibration

variable {Fields Keys Origins Data : Type} {length : Nat} {μ : Products M}
    {G₀ : Hot.Agenda T p Data Keys Origins Fields e.early.d.toNat}


theorem prepare (G₀ : Hot.Agenda T p Data Keys Origins Fields e.early.d.toNat)
    (ready : G₀.Ready length) (μ : Products M) (P : Area k)
    (lower : Nat) (floor : Int) :
    ∃ (C₀ : G₀.Clock length P.τ μ.order) (r : Level k),
      lower<C₀.budget.m ∧ floor<r.W ∧ C₀.budget.m∣r.W.toNat := by
  obtain ⟨u,h⟩ := G₀.clocks ready P.τ μ.positive lower
  obtain ⟨r,v,d⟩ := next P u.budget floor
  exact ⟨u,r,h,v,d⟩

variable (P : Area k)
    (Step : G₀.Clock length P.τ μ.order)
    (N : r.System Y c) (reserve : Nat) (letter : A)
    (good : Step.budget.m∣r.W.toNat)

def numbers : Meter (P.control N reserve letter) :=
  meter P N reserve letter Step.budget good

theorem prepared (ready : G₀.Ready length) (mature : μ.order≤P.τ) :
    Hot.Prepared (numbers P Step N reserve letter good) T Step.read :=
  ⟨G₀.verified ready,μ.stable N reserve letter mature
    (Nat.dvd_trans Step.budget.prior good),Step.cycle,Step.budget.before,Step.budget.trans⟩

end Calibration
end
end GSH.Fixture

