module

public import GSH.Mixed.Geom.PairedEnds

@[expose] public section

set_option autoImplicit false
namespace GSH.Relocation
open GSH.Avoider GSH.Recall GSH.Mixed GSH.Mixed.Geom Geom.Tape GSH.Mixed.Cold
open scoped Classical
noncomputable section

variable {A M V Y : Type} {L : Nat} {g : RawScale} {T : Action A M V}
    {R : Raw A g} {s : GSH.Sites.Scale} {C : Code A M}
    {t u v w l r l' r' : Geom.Tape A M Y g.d} {a b i j k n m p₀ q z : Nat}
    {F : Almanac T R s C L Y} {f : Frame A M Y g.d}
    {i' j' k' q' n' m' fore aft : Nat}

open Dispatch PacketSpec Settling Assimilation Rejoin Incidence
variable {p : Param} {H E : Type}
    {K : Dispatch.Service T p} {P : Pinning.Config E K.n K.τ}
    {S : Dispatch.Station K P}
    {ψ : In p V} {φ : Out p M V} {msg : HName p} {post post' : Option Nat}
    {x x' : Nat} {Aux : Type} {a₀ : Beacon.Tables p} {l₀ : Nat}
    {D : Beacon.Ports a₀ l₀} {F₀ : Almanac T R s C L (Record D M V b Aux)}
    {t₀ v₀ u₀ w₀ : Program A M V D b Aux g.d}
    {G₀ : Board K H (Record D M V b Aux) g.d}
open Bidding Beacon Mix.Microscopic
variable {γ : Orbit.Lamp A} {Z₀ : D.E.Coarse γ.k}
    {a₁ a₂ c₁ c₂ d₀ d₁ : PortRef A M V D b Aux g.d}
    {h r₀ cut cut' : Nat} {δ₀ ζ : Int} {mark mark' : Int → Prop}
    {log : Journal A M (Record D M V b Aux) g.d} {miss : Nat → Prop}
    {H₀ : Bidding.Screen t₀ L} {goal : D.Item}

variable {t₁ v₁ u₁ w₁ z₀ z₁ : Program A M V D b Aux g.d}
  {u₂ v₂ t₂ u₃ v₃ t₃ : Program A M V D b Aux g.d}
  {log' : Journal A M (Record D M V b Aux) g.d}
  {i₁ j₁ k₁ q₁ n₁ m₁ i₂ j₂ k₂ q₂ n₂ m₂ a' b' r₁ r₂ r₃ : Nat}
  {f₀ f₁ : Frame A M (Record D M V b Aux) g.d}
  {c₀ c₃ a₃ : PortRef A M V D b Aux g.d}
  {a₁' a₂' c₁' c₂' : PortRef A M V D b Aux g.d}

open GSH.Fixture
namespace Paired
variable (pair : Paired L t₀ t₁ i i' j j')
include pair

theorem first (known : a₁.Known L t₀) (late : i≤a₁.output) :
    ∃ a, FirstRole L t₀ i a := by
  induction len : a₁.output using Nat.strongRecOn generalizing a₁ with
  | ind n ih =>
    by_cases h : ∃ c : PortRef A M V D b Aux g.d, c.Known L t₀ ∧ i≤c.output ∧
        c.output<a₁.output
    · obtain ⟨c,k,u,v⟩ := h
      exact ih _ (show c.output<n by omega) k u rfl
    obtain ⟨z,k,m,b,_⟩ := pair.forward _ known late
    obtain ⟨y,l,p,q,_⟩ := pair.backward _ k (Nat.le_of_lt m)
    have eq := q.output
    have := b.output
    exact ⟨a₁,known,by omega,fun x k u => Nat.le_of_not_gt fun v => h ⟨x,k,u,v⟩⟩

theorem roles : RoleSeam L t₀ t₁ j j' i i' := by
  by_cases yes : ∃ a : PortRef A M V D b Aux g.d, a.Known L t₀ ∧ i≤a.output
  · obtain ⟨a,k,u⟩ := yes
    obtain ⟨z,f⟩ := pair.first k u
    obtain ⟨z',k',u',m,r⟩ := pair.forward z f.known (Nat.le_of_lt f.later)
    refine Or.inr ⟨z,z',f,⟨k',u',?_⟩,m,r.tail pair.old pair.new pair.pos m.output⟩
    intro y k v
    obtain ⟨x,q,h,w,_⟩ := pair.backward y k v
    have := f.first x q (Nat.le_of_lt h)
    have := w.output
    have := m.output
    omega
  have no : ∀ a : PortRef A M V D b Aux g.d, a.Known L t₀ → i≤a.output → False :=
    fun _ k l => yes ⟨_,k,l⟩
  have none : ∀ a : PortRef A M V D b Aux g.d, a.Known L t₁ → i'≤a.output → False := by
    intro a k l
    obtain ⟨x,k',u',_⟩ := pair.backward a k l
    exact no x k' (Nat.le_of_lt u')
  exact .inl ⟨⟨pair.pos,fun a k v => (no a k v).elim,
    fun a k v => (none a k v).elim⟩,fun _ c k v => (no c k.2.1 v).elim,
    fun _ c k v => (none c k.2.1 v).elim⟩

end Paired
end
end GSH.Relocation

