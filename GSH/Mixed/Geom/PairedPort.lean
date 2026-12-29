module

public import GSH.Mixed.Geom.PairedFirst
public import GSH.Boundary.Force

@[expose] public section

/-! An aligned active output has the same forced status and place
because its end trim and its literal remaining tape are fixed. -/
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

theorem port (old : i≤j) (_new : i'≤j') (wide : 10*g.d<k)
    (in₀ : Port t₀ (j+k)) :
    ∃ in₁ : Port t₁ (j'+k), in₀.place+j'=in₁.place+j ∧ (in₀.forced ↔ in₁.forced) := by
  obtain ⟨d⟩ := in₀.read.display pair.old
  have active : d.frame.kind≠.passive := by rw [←d.kind];exact in₀.active
  let a := Cove.name d.pre d.frame
  have name : a.Known L t₀ := Cove.known active d.valid d.eq
  have loc : a.output=in₀.x := by
    change endAt d.pre d.frame=_
    have := d.place
    unfold endAt headAt width at *
    omega
  have low := in₀.lower
  have high := in₀.upper
  obtain ⟨c,other,_,shift,w,r,r'⟩ := pair.forward a name (by omega)
  have out := shift.output
  have kind := name.long.2.2
  obtain ⟨_,hk,hj,_,hv⟩ := in₀.read.same r pair.old in₀.active kind
    (by have := pair.pos;omega) (by have := pair.pos;omega)
  let in₁ : Port t₁ (j'+k) :=
    ⟨c.output,c.kind,c.data.val.endTrim,c.saved,w,r',other.long.2.2,by omega,by omega⟩
  refine ⟨in₁,?_,?_⟩
  · unfold Port.place
    dsimp only [in₁]
    rw [←shift.trim,hj,hv]
    omega
  unfold Port.forced
  dsimp only [in₁]
  rw [←shift.kind,hk]

theorem forward_port (F : Almanac T R s C L (Record D M V b Aux))
    (old : i≤j) (new : i'≤j') :
    Boundary.Forward (F.actual t₀ pair.old) (F.actual t₁ pair.new) j j' := by
  intro k wide z forced
  obtain ⟨z',_,eq⟩ := pair.port old new (by have := F.space.facts;omega) z
  exact ⟨z',eq.mp forced⟩

theorem answers (F : Almanac T R s C L (Record D M V b Aux))
    (old : i≤j) (new : i'≤j') (width : 110*s.R≤k) :
    Answers (F.actual t₀ pair.old) (F.actual t₁ pair.new) j j' k :=
  fun z => .inl (pair.port old new (by have := F.space.facts;omega) z)

end Paired
end
end GSH.Relocation

