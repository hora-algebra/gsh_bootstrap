module

public import GSH.Greeting.Current

@[expose] public section

/-!
The early angular choices and the spare quotas do not depend
on the low station. The halo, separation, numbers of angular
copies and size of the diagnostic table may be enlarged here.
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

theorem count (k : Nat) : 2*(k*2+k*k+1)≤100*(k+2)^3 := by
  have b : (k+2)^2≤(k+2)^3 := by
    rw [Nat.pow_succ]
    exact Nat.le_mul_of_pos_right _ (by omega)
  rw [Nat.pow_two,Nat.add_mul,Nat.mul_add] at b
  omega

def orders (R : Header.Ready K D) (pad tolerance : Int) (table losses : Nat) :
    Necklaces.Budget where
  pad := pad
  tolerance := tolerance
  table := max (bound R.lamp) table
  losses := losses

theorem allocated (R : Header.Ready K D) (w : Necklaces.Data R)
    (p ws : Int) (table losses : Nat) :
    let q := guarded R w (orders R p ws table losses)
    Circuit.Budget q.config R.lamp n := by
  intro q
  refine ⟨?_,?_,q.room.2,(copies R w _).1⟩
  · exact count D.order.toNat
  · apply Nat.le_trans _ q.display
    exact Nat.mul_le_mul (Nat.le_max_left ..) (Nat.le_max_left ..)

theorem first (C : Clock D a) : U.total∣a.total := by
  apply Int.dvd_trans _ a.fine
  rw [a.product,C.absolute]
  exact Int.dvd_trans (Int.dvd_trans (Int.dvd_mul_right ..)
    (Int.dvd_mul_right ..)) (Int.dvd_mul_right ..)

theorem spread (R : Header.Ready K D) (w : Necklaces.Data R) (b : Necklaces.Budget) :
    10*(guarded R w b).config.D<R.lamp.Q := by
  have := R.gap.2
  have := R.positive
  change 10*R.stride<R.cutoff
  omega

end
end GSH.Fixture

