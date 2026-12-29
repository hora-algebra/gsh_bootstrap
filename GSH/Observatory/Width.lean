module

public import GSH.Realm.Opening
public import GSH.Intervals.Accurate

@[expose] public section

/-!
Every offset used in a small interval falls both in the
direct projection range and, after division by a pitch,
in the signed gate-comparison range.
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


def Fits (k : First e) (s : GSH.Sites.Scale) := 20*(s.δ:Int)≤k.Z

namespace Fits

theorem slot (h : Fits k s) (i : Intervals.Slot s) :
    -k.Z≤Intervals.Slot.valAt s i ∧ Intervals.Slot.valAt s i≤k.Z := by
  have p : i.val<40*s.δ+1 := i.isLt
  unfold Fits at h
  unfold Intervals.Slot.valAt
  omega

theorem divide (r : Level k) (ρ : Pitch r.plan) (h : -k.Z≤δ ∧ δ≤k.Z) :
    -r.W<(δ-e.early.reach)/ρ.q ∧ (δ-e.early.reach)/ρ.q<r.W := by
  have u := r.tune.thick
  change 1000*(e.B+k.Y+k.Z+1)≤r.W at u
  have h₁ := k.bottom.bp
  have h₂ := k.bottom.yn
  have := e.spine
  have := k.range
  have := S.F.toFrame.positive
  have low : (1-r.W)*ρ.q≤δ-e.early.reach := by
    have := Int.mul_le_mul_of_nonpos_left (show 1-r.W≤0 by omega)
      (show 1≤ρ.q from ρ.pos)
    rw [Int.mul_one] at this
    omega
  have high : δ-e.early.reach<r.W*ρ.q := by
    have := Int.mul_le_mul_of_nonneg_left (show 1≤ρ.q from ρ.pos)
      (show 0≤r.W by omega)
    rw [Int.mul_one] at this
    omega
  have := (Int.le_ediv_iff_mul_le ρ.pos).mpr low
  exact ⟨by omega,
    (Int.ediv_lt_iff_lt_mul ρ.pos).mpr high⟩

end Fits
end
end GSH.Fixture

