module

public import GSH.Calibration.Products

@[expose] public section

/-!
The remaining width is divisible by the whole late
calibration and by every previously reserved inner order.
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


theorem next (P : Area k) (budget : Cold.Budget cycle e.early.d.toNat P.τ keep)
    (floor : Int) :
    ∃ r : Level k, floor<r.W ∧ budget.m∣r.W.toNat := by
  obtain ⟨r,v,u⟩ := level k (show 0<(budget.m:Int) by have := budget.short;omega) floor
  refine ⟨r,v,Int.natCast_dvd_natCast.mp ?_⟩
  rwa [Int.toNat_of_nonneg (Int.le_of_lt r.positive)]

theorem base (N : r.System Y c) (reserve : Nat) {q : Nat} (ok : q∣r.W.toNat) :
    q≤(ground N reserve).base := by
  have := r.positive
  have a := Nat.le_of_dvd (show 0<r.W.toNat by omega) ok
  have f : r.W≤N.s.C := N.s.wc
  have b := Int.le_of_dvd N.s.basePos (Int.dvd_trans N.s.bottom
    (Int.dvd_trans N.s.center N.s.units))
  have := (ground_fits N reserve).base
  omega

theorem divisible (N : r.System Y c) (reserve : Nat) {q : Nat} (ok : q∣r.W.toNat) :
    q∣(ground N reserve).period := Nat.dvd_trans ok (RecordView.Linked.order N reserve)

def meter (P : Area k) (N : r.System Y c) (reserve : Nat) (letter : A)
    (budget : Cold.Budget cycle e.early.d.toNat P.τ keep) (div : budget.m∣r.W.toNat) :
    Meter (P.control N reserve letter) :=
  budget.meter (base N reserve div) (divisible N reserve div)

end Calibration
end
end GSH.Fixture

