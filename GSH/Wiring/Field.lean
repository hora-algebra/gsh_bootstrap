module

public import GSH.Wiring.Record

@[expose] public section

/-!
Bounds on the initial position, end and onset of a genuine
long placement. Tuples are chosen only after these bounds.
No placement is allowed to determine the group exclusion.
-/
set_option autoImplicit false
namespace GSH.Wiring
noncomputable section
open Classical Mixed Mixed.PacketSpec Setup Dispatch Necklaces CountClock
variable {A M V P R I J H E X Y : Type} {T : Avoider.Action A M V} {p : Param}
    {U : Beacon.Tables p} {n : Nat} {D : Beacon.Ports U n}
    {K : Service T p} {c : Nat}
variable {G : Pinning.Config E K.n K.τ} {S : Station K G}
    {f g : High.Line A} {q v x y z Q d u r δ m ℓ : Int}

variable {C : Equipment S D Q} {π : Plan J H S.tag}
    {L : Orbit.Lamp A} {a₀ : Orbit.Factors L} {clock : Clock D a₀}
    {J₀ : Instructions D M V} {role : Physical.Role K.n}
    {veto display : Int → Prop} {Δ : Int → Prop}
variable {h : H} {k b left α Z e num step : Int} {t : S.tag}

variable {C₀ : Equipment S D L.Q}
    {N : CountClock.Machine π I Y c} {j : Pitch π} {R₀ : Pilot.Registry S.tag num S.F.N}
    {C₁ : Harness C₀ π} {s t₀ : Screen} {aux : Y}
    {a₁ w₁ : N.Arm} {k₀ : Nat} {H₀ : Header D M V}

structure Field (N : CountClock.Machine π I Y c) (j : Pitch π) (L : Orbit.Lamp A)
    (num x z left ℓ r m : Int) : Prop where
  long : 30*N.s.C≤m
  short : N.s.theta m<1000
  early : S.F.N≤π.d
  area : Station.margin L π.d num≤π.Z
  large : π.d≤π.Z
  lag : -π.Z+2*π.d≤x-left ∧ x-left≤π.Z-2*π.d
  start : ℓ-left≤π.Z
  tail : -π.Z≤r-left-j.q*m ∧ r-left-j.q*m≤π.Z
  digit : Digit S.F.N z

namespace Field
variable (a : Field N j L num x z left ℓ r m)

include a
theorem near (α u : Int) (d : Digit j.q α) (n : Digit S.F.N u) :
    (-π.Z≤α-(x-left+u) ∧ α-(x-left+u)≤π.Z) ∧
    (-π.Z≤α-(x+z-left) ∧ α-(x+z-left)≤π.Z) ∧ (-π.Z≤u-z ∧ u-z≤π.Z) := by
  have := a.early;have := a.large;have := a.lag;have := a.digit.1;have := a.digit.2
  have := d.1;have := d.2;have := n.1;have := n.2;have := j.size
  omega

omit a in theorem product {j : Pitch π} {u : Int} (hi : 8*N.s.C≤u) : 8*N.s.C≤j.q*u := by
  have e := Int.mul_le_mul_of_nonneg_right (show 1≤j.q from j.pos)
    (show 0≤u by have := N.s.cp;omega)
  rw [Int.one_mul] at e
  exact Int.le_trans hi e

theorem margins (d : Digit j.q α) (k y : Int) (eq : k+y=m)
    (large : 8*N.s.C≤k) (endwide : 8*N.s.C<y) :
    max x ℓ + Station.margin L π.d num≤left+j.q*k+α ∧
      left+j.q*k+α+Station.margin L π.d num≤r := by
  have := product (N:=N) (j:=j) large
  have := product (N:=N) (j:=j) (Int.le_of_lt endwide)
  have gap := a.tail
  rw [←eq,Int.mul_add] at gap
  have := a.start;have := a.lag;have := a.area;have := N.nearC
  have := d.1;have := d.2;have := j.size;have := a.large
  omega

theorem runway : S.Runway L π.d num x ℓ r := by
  refine ⟨a.early,?_⟩
  have := product (N:=N) (j:=j) (u:=m) (by have := a.long;have := N.s.cp;omega)
  have := a.start;have := a.lag;have := a.area;have := N.nearC
  have := a.tail;have := j.size;have := j.pos;omega

theorem pack (C₁ : Harness C₀ π) (t : S.tag)
    (d : Digit j.q α) (n : Digit S.F.N u) :
    ∃ h, π.tag h=t ∧ π.pitch h=j.q ∧ C₁.lead h=x-left ∧ C₁.nominal h=u ∧
      C₁.phase h=α ∧ π.legal h := by
  have := j.pos; have := j.size; have := a.lag; have := n.1; have := n.2
  have := a.early;have := a.large
  obtain ⟨i,k,v,t₁,t₂,t₃⟩ := C₁.send t (x-left) _ u _ d (by omega) (by omega)
    (by omega) (by omega) (by omega)
  refine ⟨i,k,v,t₁,t₂,t₃,?_,?_,?_⟩
  · rwa [v]
  · rwa [v]
  · rw [C₁.offset,t₁,t₂,t₃];exact (a.near _ _ d n).1

end Field
end
end GSH.Wiring
