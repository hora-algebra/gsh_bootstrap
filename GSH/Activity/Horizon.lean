module

public import GSH.Activity.Daylight

@[expose] public section

/-! The second full arrival after a single left already
suffices. A recent payment can be part of its history. -/
set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Geom.Tape Avoider Dispatch PacketSpec
open scoped Classical
noncomputable section
variable {A M V H Y E : Type} {T : Action A M V} {p : Param}
    {s : GSH.Sites.Scale} {g : RawScale} {R : Raw A g}
    {C : Code A M} {L : Nat}
    {K : Dispatch.Service T p} {P : Pinning.Config E K.n K.τ}
open Incidence
variable {U : Beacon.Tables p} {n b : Nat} {D : Beacon.Ports U n} {Aux : Type}
open GSH.Recall
variable {d : Nat} {w v : Journal A M (Record D M V b Aux) g.d} {i j h r q z : Nat}
    {a c : PortRef A M V D b Aux g.d}
namespace Almanac
variable (F : Almanac T R s C L (Record D M V b Aux))
open Mix.Microscopic
variable {B : GSH.Orbit.Lamp A} (Z : D.E.Coarse B.k)
variable {F Z} {W : Lens} {m : PortRef A M V D b Aux g.d}
    {c₀ x : Nat} {t y q₀ v₀ : Int} {brief : Option Int}

theorem double (r0 : r≤i) (ok : permitted L w) (pending : Pending w r)
    (room : block (F.changed w) i + 2≤block (F.changed w) j) :
    ∃ z, F.Later 2 w i z ∧ z≤j ∧ i+5*s.δ≤z := by
  let P := F.changed w
  let n := block P i
  let f := P.pick 0
  let a := P.chart.step f n
  let b := P.chart.step f (n+1)
  have seen : b≤j ∧ b<P.bound := (P.lt_label (x:=j) (f:=f) (i:=n+1)).mp room
  have start : i<a := by
    have e : min (i+1) P.bound≤a := P.label_le.mp (Nat.le_refl (P.label f i))
    have l : a<b := P.next_adv a
    omega
  have next : (F.line (Journal.erase w)).next a=b :=
    ((pending.after _).successor (show r≤a by omega)).symm
  have visit : Attend P a := ⟨Nat.lt_trans (P.next_adv a) seen.2,n,rfl⟩
  have power := (F.measured _ ok).steps_long (p:=a) visit.alive.2
    (by rw [next];exact seen.2)
  have num : block P b=n+1+1 := P.visit rfl seen.2
  exact ⟨b,⟨by omega,⟨seen.2,n+1,rfl⟩,Nat.le_of_eq num⟩,seen.1,by omega⟩

theorem exposed (ok : permitted L w) (small : B.Q≤s.g)
    (position : c₀≤m.output+3*g.d)
    (pending : Pending w r) (r0 : r≤m.output)
    (room : block (F.changed w) m.output+2≤block (F.changed w) j)
    (nx : Next (Compass.ray B R.letter (Journal.erase w)) c₀ t)
    (clear : Unmarked (Tape.observed T R (Journal.erase w)) (c₀+20*s.R) (t+B.k).toNat) :
    ∃ z, F.Later 10 w m.output z ∧ t+B.k≤z := by
  obtain ⟨v,m,_,far⟩ := double r0 ok pending room
  refine ⟨v,⟨m.1,m.2.1,by have := m.2.2;omega⟩,?_⟩
  by_cases late : t+B.k≤v
  · exact late
  have := F.space.facts
  have := F.space.large
  apply Compass.by_site B (F.actual (Journal.erase w) ok) small
    (Int.natCast_nonneg _) (by omega) m.2.1.alive nx
  rw [Int.toNat_natCast]
  exact clear.inside (Nat.le_refl _) (by omega)

end Almanac
end
end GSH.Mixed.Cold
