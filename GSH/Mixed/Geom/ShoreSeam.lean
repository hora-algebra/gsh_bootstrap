module

public import GSH.Mixed.Geom.ShoreJoint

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
    {r₀ cut cut' : Nat} {δ₀ ζ : Int} {mark mark' : Int → Prop}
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

open Journal
variable {J₁ : Dispatching F₀} {E₁ : Ledger F₀}
    {path path' : Recall.Line} {z₃ z₄ : V}
    {hist hist' : Start p M V} {cache cache' : Stored p M V}
    {r₃' : Nat} {G : Board K H (Record D M V b Aux) g.d}


set_option maxHeartbeats 1400000 in
theorem MatchedLinks.seam
    (h : MatchedLinks F₀ J₁.S J₁.B (erase log) (erase log') q q' j j' k)
    (pending : Pending log q) (pending' : Pending log' q')
    (old : Frontier E₁ log q) (new : Frontier E₁ log' q')
    (west : EchoTable.before F₀ log q=EchoTable.before F₀ log' q')
    (small : b≤L) (voice : E₁.voice=F₀.voices a₀ J₁.prompt)
    (far : block (F₀.changed log) q+500<block (F₀.changed log) (headAt log))
    (far' : block (F₀.changed log') q'+500<block (F₀.changed log') (headAt log')) :
    ∃ r r', HHSeam J₁ E₁ log log' q q' j j' (j+k) (j'+k) r r' := by
  obtain ⟨r,one⟩ := shore old.ok old.here pending far
  obtain ⟨r',two⟩ := shore new.ok new.here pending' far'
  refine ⟨r,r',h.horizon pending pending' one two old new west small,
    h.close.toSuffix,(h.start pending pending').2,h.anchor,high h.main h.phase voice,?_⟩
  intro i i' late early eq active
  have signs := Later.locations a₀ eq
  exact high (h.following pending pending' one two late early eq active) signs.1 voice

end
end GSH.Relocation


