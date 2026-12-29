module

public import GSH.Relocation.Permits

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


def duplex (d e : Dispatch.Lists p) : Dispatch.Lists p :=
  ⟨⟨d.ranges.L,e.ranges.R,d.ranges.W,e.ranges.Z⟩,
   d.back,e.ahead,d.old,e.new,
   ⟨d.limited.old,e.limited.new,d.limited.before,e.limited.after⟩,
   d.past,e.future⟩

def inventory (size : Sized E₁ (l₁+3)) (pd : WellFormed L t₀) (pu : WellFormed L u₀)
    (i i' : Nat) (hist : Replacement p) (r₀ : Nat) (δ₀ : Int) : Dispatch.Lists p :=
  duplex (anchorsAt size pu i' hist r₀ δ₀) (PortPack.anchors size pd i hist r₀)

variable {pd : WellFormed L t₀}

theorem permitted (fin : F₀.Final) (ca : PortPack.Causal E₁) (voice : E₁.voice=F₀.voices a₀ val)
    (visit : Attend (F₀.changed log) i')
    (ok : Authorized F₀ S G₀ (erase log) i' x q (S.west tag) φ post msg)
    (wait : Cold.Pending log r₀)
    (same : Smooth R.letter u₀ (erase log) i')
    (tagged : S.read tag=req.call)
    (start : EqAt a₀ δ₀ i i')
    (chosen : req.Ready (queried (inventory size pd pt i i' hist r₀ δ₀) F₀ t₀ miss i j h) i j) :
    Archive.allows E₁ hist log r₀ i' (E₁.announce log i') := by
  have app : PortPack.Approach F₀ log u₀ r₀ i' i' :=
    ⟨fin,ok.valid.1,pt,wait,same.symm,Nat.le_refl _,fun _ _ a => a,fun _ e _ => e⟩
  have e := Endorse.now voice ok
  change ColumnsAt a₀ 0 (Future.place (.high (S.read tag).1.x) i') _ at e
  rw [tagged] at e
  exact Endorse.Prior.checked app ca visit e (l₀:=l₁) (admit start chosen.left)

end
end GSH.Relocation
