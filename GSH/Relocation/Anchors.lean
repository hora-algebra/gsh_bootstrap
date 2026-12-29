module

public import GSH.Relocation.View
public import GSH.Endorse.Survey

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

open Journal Hot GSH.Mixed.Cold.PortPack Endorse
variable {E₁ : Ledger F₀} {hist : Replacement p} {l₁ : Nat}
    {size : Sized E₁ (l₁+3)} {pt : WellFormed L u₀}
    {χ : Color p} {tag : S.tag} {req : Instructions D M V}
    {val : F₀.Prompt S G₀}

def rows (E₁ : Ledger F₀) (l₁ : Nat) (u₀ : Program A M V D b Aux g.d) (i' : Nat)
    (hist : Replacement p) (r₀ : Nat) (δ₀ : Int) :=
  PortPack.array E₁ u₀ (PortPack.budget p (l₁+3) E₁.radius) i' hist r₀ δ₀

def anchorsAt (size : PortPack.Sized E₁ (l₁+3))
    (pt : WellFormed L u₀) (i' : Nat) (hist : Replacement p) (r₀ : Nat) (δ₀ : Int) :
    Dispatch.Lists p :=
  PortPack.bundle (rows E₁ l₁ u₀ i' hist r₀ δ₀) (size.enough pt i' hist r₀ δ₀)

theorem movedRow (a₀ : Tables p) (δ₀ : Int) (f : Beacon.Past p) :
    RowsAt a₀ δ₀ (PortPack.move a₀ δ₀ f) (PortPack.move a₀ 0 f) := by
  change a₀.channel.table.store 0 (a₀.channel.table.store δ₀ f.row)=
    a₀.channel.table.store δ₀ (a₀.channel.table.store 0 f.row)
  rw [GSH.Forecast.Table.store_twice,GSH.Forecast.Table.store_twice]
  simp

theorem stored {y : Beacon.Past p}
    (seen : (listAt E₁ l₁ u₀ i' hist r₀).L y) (δ₀ : Int) :
    ∃ z, (rows E₁ l₁ u₀ i' hist r₀ δ₀).L z ∧ RowsAt a₀ δ₀ z y := by
  rcases seen with (⟨l,a,rfl⟩|⟨j,h,rfl⟩)|⟨v,d,rfl⟩
  · exact ⟨_,.inl (.inl ⟨l,a,rfl⟩),movedRow ..⟩
  · exact ⟨_,.inl (.inr ⟨j,h,rfl⟩),movedRow ..⟩
  exact ⟨_,.inr ⟨v,d,rfl⟩,movedRow ..⟩

theorem admit (start : EqAt a₀ δ₀ i i')
    (ok : (rows E₁ l₁ u₀ i' hist r₀ δ₀).openTest a₀ i χ) :
    (listAt E₁ l₁ u₀ i' hist r₀).openTest a₀ i' χ := by
  intro y mem
  obtain ⟨v,f,e⟩ := stored mem δ₀
  exact mt (same_signed e (start.column _)).mpr (ok v f)

end
end GSH.Relocation
