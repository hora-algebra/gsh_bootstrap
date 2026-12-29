module

public import GSH.Mixed.Geom.Shore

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

open Journal
variable {J₁ : Dispatching F₀} {E₁ : Ledger F₀}
    {path path' : Recall.Line} {z₃ z₄ : V}
    {hist hist' : Start p M V} {cache cache' : Stored p M V}
    {r₃' : Nat} {G : Board K H (Record D M V b Aux) g.d}


theorem modular (e : EqAt a₀ δ₀ ζ x) :
    EqAt a₀ δ₀ (ζ%a₀.total) ((x:Int)%a₀.total) := by
  unfold EqAt
  rw [Int.emod_emod]
  exact Eq.trans e (Mix.Residues.congr_sub (Int.emod_emod _ _).symm rfl)

theorem high (result : Retains F₀ J₁.S J₁.B t₀ u₀ i i' j j')
    (phase : EqAt a₀ ((j':Int)-j) i i') (voice : E₁.voice=F₀.voices a₀ J₁.prompt) :
    StableHigh J₁ E₁ t₀ u₀ i i' j j' := by
  refine ⟨result,?_⟩
  have ha : EqAt a₀ ((j':Int)-j) (F₀.anchor J₁.S J₁.B t₀ i) (F₀.anchor J₁.S J₁.B u₀ i') := by
    unfold Almanac.anchor
    rw [result.both]
    split
    · exact (Later.locations a₀ result.first).1
    exact phase
  rw [voice]
  change RowsAt _ _ (F₀.highRowAt _ _ _ _ _) (F₀.highRowAt _ _ _ _ _) ∧
    ColumnsAt _ _ (F₀.highColumnAt _ _ _ _ _) (F₀.highColumnAt _ _ _ _ _)
  unfold Almanac.highRowAt Almanac.highColumnAt
  rw [result.signal]
  exact ⟨(modular ha).row _,(modular phase).column _⟩

theorem westward
    (eq : Ink.physical J₁ E₁ log i q hist cache z₃=Ink.physical J₁ E₁ log' i' q' hist' cache' z₄) :
    EchoTable.before F₀ log q=EchoTable.before F₀ log' q' :=
  congrArg Ink.raw eq

end
end GSH.Relocation


