module

public import GSH.Fixture.Line
public import GSH.Incidence.Copies

@[expose] public section

/-!
The bottom digit is chosen after the lift orders and before the
finite transition system for long stretches. In particular T and
the signed representative bound are available without W.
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


structure First (e : Line C a) where
  Y : Int
  Z : Int
  capacity : Nat
  bottom : Counter.Bottom (Wiring.Record S.tag Z) e.B Y Z
  order : Y≤Z
  reserve : 1000*e.early.Ys≤Z
  margins : Station.margin L e.early.d e.early.num≤Z

theorem firstStep (e : Line C a) (y z : Int) :
    ∃ k : First e, y≤k.Y ∧ z≤k.Z := by
  let v := max y 0
  let w := max (max v z) (max (1000*e.early.Ys)
    (Station.margin L e.early.d e.early.num))
  obtain ⟨b⟩ := Counter.bottom (Wiring.Record.listed S.F.tags w) e.period.wp
    (show 0≤v by unfold v;omega) (show 0≤w by unfold w v;omega)
  exact ⟨⟨v,w,0,b,by unfold w;omega,by unfold w;omega,by unfold w;omega⟩,
    by change y≤v;unfold v;omega,by change z≤w;unfold w;omega⟩

namespace First
variable {e : Line C a} (k : First e)

-- Changing this storage never alters any early datum.
def more (n : Nat) : First e := {k with capacity:=n}
abbrev post := Fin (k.capacity+1)

abbrev Label := Wiring.Record S.tag k.Z
theorem listed : Listed k.Label := Wiring.Record.listed S.F.tags _
def lens : Incidence.Lens := ⟨k.bottom.T,k.Y,k.Z,k.bottom.tp,k.bottom.yn,k.order⟩
def cap := k.lens.cap e.early.d.toNat

theorem total (clock : Clock D a) : U.total∣k.lens.T :=
  Int.dvd_trans (e.base clock) k.bottom.div

theorem room : k.Z≤(k.cap:Int) := by
  have t := Int.le_max_left k.Z (k.Y+k.bottom.T)
  have := k.bottom.xn
  have u := Int.mul_le_mul_of_nonneg_left
    (show (1:Int)≤e.early.d.toNat by have := e.positive;omega)
    (show 0≤max k.Z (k.Y+k.bottom.T) by omega)
  rw [Int.mul_one] at u
  unfold cap lens Incidence.Lens.cap
  simp only
  omega

end First

/-- A free late multiple, with no changes to the bottom
codes and hence no change to their early alphabet. -/
structure Level {e : Line C a} (k : First e) where
  W : Int
  positive : 0<W
  factor : k.bottom.size∣W
  height : Int
  high : 2≤height
  divisible : ∀ q, 0<q → q≤e.early.d → q*W∣height

theorem level {e : Line C a} (k : First e) (p : 0<x) (limit : Int) :
    ∃ r : Level k, limit<r.W ∧ x∣r.W := by
  obtain ⟨W,h,w,f,d⟩ := k.bottom.width x p limit
  obtain ⟨j,t,v⟩ := CountClock.bundle e.early.d.toNat
  have high : 2≤j*W := by
    have u := Int.mul_le_mul_of_nonneg_left (show 1≤W by omega) (show 0≤j by omega)
    rw [Int.mul_one] at u
    omega
  exact ⟨⟨W,w,f,j*W,high,fun q lo hi =>
    Int.mul_dvd_mul (v q (by omega) (by omega)) (Int.dvd_refl _)⟩,h,d⟩

end
end GSH.Fixture

