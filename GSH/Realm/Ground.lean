module

public import GSH.Realm.Range

@[expose] public section

/-!
Realization of RawScale with fixed d. The field G can be
raised after all previous constants have been supplied.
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

variable {τ pre reserve : Nat}


def ground (N : r.System Y c) (reserve : Nat) : RawScale where
  d := e.early.d.toNat
  base := N.s.base.toNat
  turns := N.s.Z.toNat
  G := 10000*N.s.base.toNat*e.early.d.toNat+reserve
  positive := by have := e.positive;omega
  thick := by
    have a : 1≤N.s.C.toNat := by have := N.s.cp;omega
    have b := Nat.mul_le_mul_right e.early.d.toNat (Nat.mul_le_mul_left 100 a)
    have := foundation_nat N
    have := e.positive
    omega
  room := Nat.le_add_right _ _

theorem ground_fits (N : r.System Y c) (reserve : Nat) :
    Counter.Fits N.s (ground N reserve) :=
  ⟨Int.toNat_of_nonneg (Int.le_of_lt N.s.basePos),Int.toNat_of_nonneg (Int.le_of_lt N.s.turns)⟩

structure Area {e : Line C a} (k : First e) where
  pre : Nat
  τ : Nat
  ample : 100*e.early.d.toNat≤pre
  bounded : 4*(pre:Int)+e.early.d≤k.Z
  early : 2*L.Q.toNat+2≤τ
  small : (τ:Int)≤e.early.d

def area (k : First e) (τ : Nat) (early : 2*L.Q.toNat+2≤τ)
    (small : (τ:Int)≤e.early.d) : Area k where
  pre := 100*e.early.d.toNat
  τ := τ
  ample := Nat.le_refl _
  bounded := by have := k.range;have := e.positive;omega
  early := early
  small := small


theorem from_pad (τ : Nat) (p : 2*(τ:Int)*L.Q≤G.pad) (e : Line C a) :
    (τ:Int)≤e.early.d := by
  have early : 1≤L.Q := by
    have := L.pos;have := L.stride;have := L.gap;have := L.radius;have := L.look
    omega
  have q := Int.mul_le_mul_of_nonneg_left early (show 0≤2*(τ:Int) by omega)
  rw [Int.mul_one] at q
  have := e.before
  omega

end
end GSH.Fixture

