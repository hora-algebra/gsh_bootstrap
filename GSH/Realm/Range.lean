module

public import GSH.Optics.Delivery
public import GSH.Counter.Control
public import GSH.Mixed.Geom.Ordinary
public import GSH.Mixed.Geom.SignedQuiet

@[expose] public section

/-!
Calibrate the actual raw projection, with phase covariance,
against the physical count orders. The additional natural
length after 10000*base*d is completely free.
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


theorem Line.before (e : Line C a) :
    L.Q≤G.pad ∧ G.pad<e.early.d := by
  have a : G.pad<S.F.a := S.B.lower_bound
  have := S.width_bounds
  have := e.large
  unfold Station.width at *
  exact ⟨e.setup,by omega⟩

theorem First.range (k : First e) : 1000*e.early.d≤k.Z := by
  have := k.reserve
  have := e.broad
  omega

theorem scope (N : r.System Y c) : 1000*e.early.d≤N.s.C :=
  Int.le_trans k.range N.nearC

theorem foundation (N : r.System Y c) :
    100*N.s.C*e.early.d≤N.s.base := by
  have a : e.early.d≤N.s.Q := by
    have := scope N
    have := e.positive
    unfold Counter.Scale.Q Counter.Scale.M
    omega
  have b : 100*N.s.C≤N.s.M := by unfold Counter.Scale.M;have := N.s.cp;omega
  exact Int.le_trans
    (Int.mul_le_mul_of_nonneg_left a (by have := N.s.cp;omega))
    (Int.le_trans (Int.mul_le_mul_of_nonneg_right b (Int.le_of_lt N.s.qp))
      (Int.le_of_dvd N.s.basePos N.s.units))

theorem foundation_nat (N : r.System Y c) :
    100*N.s.C.toNat*e.early.d.toNat≤N.s.base.toNat := by
  apply Int.ofNat_le.mp
  rw [Int.natCast_mul,Int.natCast_mul,Int.toNat_of_nonneg (Int.le_of_lt N.s.cp),
    Int.toNat_of_nonneg (Int.le_of_lt e.positive),Int.toNat_of_nonneg
      (Int.le_of_lt N.s.basePos)]
  exact foundation N

end
end GSH.Fixture

