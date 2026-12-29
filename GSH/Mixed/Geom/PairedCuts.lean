module

public import GSH.Relocation.Posts
public import GSH.Mixed.Geom.FrameHead

@[expose] public section

/-! Whether the held point splits an owner is invariant under a
restart on either side of a sufficiently wide charged strip. -/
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

theorem split_near (F : Almanac T R s C L (Record D M V b Aux))
    (ok : WellFormed L t₀) (rep : a₁.Mate c₁ L t₀)
    (left : a₁.output<i) (right : i≤c₁.output) :
    within F t₀ i 300 a₁.output ∧ within F t₀ i 300 c₁.output := by
  have a := rep.2.1.span ok F
  have steps := (F.line t₀).at_most s.δ rep.positions.1
  have := rep.positions.2
  have := F.space.facts
  have := (F.line t₀).ordered s.δ (Nat.le_of_lt left)
  have := (F.line t₀).ordered s.δ right
  have aa := (F.line t₀).at_most s.δ (Nat.sub_le a₁.output (100*s.δ))
  have ac := (F.line t₀).at_most s.δ (Nat.sub_le c₁.output (100*s.δ))
  have := (F.line t₀).ordered s.δ (Nat.sub_le a₁.output (100*s.δ))
  have := (F.line t₀).ordered s.δ (Nat.sub_le c₁.output (100*s.δ))
  unfold within Beacon.distance clockAt bill
  exact ⟨⟨by omega,by omega⟩,by omega,by omega⟩

theorem Link.nosplit (d : Link F₀ t₀ v₀ u₀ n m i i' fore aft)
    (lo : 502≤fore) (hi : 500≤aft) :
    NoSplit L t₀ i ↔ NoSplit L u₀ i' := by
  obtain ⟨x,x',e⟩ := d.strip (k:=300) lo hi
  have at₀ := d.pos
  constructor
  · intro h a c rep right
    apply Nat.le_of_not_gt
    intro left
    obtain ⟨a₀,c₀⟩ := split_near F₀ d.past.new rep left right
    obtain ⟨_,a',ha,da,_⟩ := e.backward rep.1 (Nat.le_refl _) a₀
    obtain ⟨_,c',hc,dc,_⟩ := e.backward rep.2.1 (Nat.le_refl _) c₀
    have := da.output
    have := dc.output
    have := h _ _ (da.mate dc rep ha hc) (by omega)
    omega
  intro h a c rep right
  apply Nat.le_of_not_gt
  intro left
  obtain ⟨a₀,c₀⟩ := split_near F₀ d.old rep left right
  obtain ⟨a',ha,da,_⟩ := e.forward rep.1 a₀
  obtain ⟨c',hc,dc,_⟩ := e.forward rep.2.1 c₀
  have := da.output
  have := dc.output
  have := h _ _ (da.mate dc rep ha hc) (by omega)
  omega

end
end GSH.Relocation

