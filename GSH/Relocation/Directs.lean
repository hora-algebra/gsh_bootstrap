module

public import GSH.Relocation.Inventory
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


variable {pd : WellFormed L t₀} {anchor : Nat} {val₀ : Future p}
open Mix.Residues
theorem directs (voice : E₁.voice=F₀.voices a₀ val)
    (ok : Authorized F₀ S G₀ w₀ i x q ψ (S.east tag) post msg)
    (tagged : S.read tag=req.call)
    (chosen : req.Ready (queried (inventory size pd pt j j' hist r₀ δ₀) F₀ t₀ miss j anchor h) j anchor)
    (origin : EqAt a₀ ζ anchor (F₀.anchor S G₀ w₀ i))
    (yes : survey E₁ t₀ l₁ j ζ val₀) :
    Beacon.Signed a₀ (E₁.voice.row w₀ i) val₀ := by
  have coord : EqAt a₀ ζ anchor ((F₀.anchor S G₀ w₀ i:Int)%a₀.total) :=
    Eq.trans origin (congr_sub (Int.emod_emod _ _).symm rfl)
  have first : RowsAt a₀ ζ (Beacon.Past.atEnd (.high req.call.1.data.Z req.call.1.data.z) anchor)
      (E₁.voice.row w₀ i) := by
    rw [voice]
    change RowsAt _ _ _ (F₀.highRowAt S G₀ a₀ w₀ i)
    rw [Almanac.highRowAt,ok.desk]
    change RowsAt _ _ _
      (Beacon.Past.atEnd (.high (S.read tag).1.data.Z (S.read tag).1.data.z) _)
    rw [tagged]
    exact coord.row _
  obtain ⟨_,seen,e⟩ := yes.sent hist r₀
  exact (same_signed first e).mp (chosen.right _ seen)


end
end GSH.Relocation
