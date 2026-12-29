import GSH.Mixed.Geom.EarlyCampaign
import GSH.Mixed.VComplete

/-! The ledger sizes precede every raw instance. -/
set_option autoImplicit false
namespace GSH.Fixture
open GSH.Mixed GSH.Mixed.PacketSpec GSH.Mixed.Geom GSH.Mixed.Cold
open GSH.Avoider GSH.Mix.Tiles GSH.Terminal GSH.Necklaces GSH.Dispatch
open scoped Classical
noncomputable section

variable {A M V E J H Y Z : Type} {T : Action A M V} {p : Param}
    {U : Beacon.Tables p} {n : Nat} {D : Beacon.Ports U n}
    {K : Service T p} {c : Nat}
    {G : Pinning.Config E K.n K.τ} {S : Station K G}
    {lamp : Orbit.Lamp A} {a : Orbit.Factors lamp}
    {C : Equipment S D lamp.Q}
    {e : Line C a} {k : First e}
    {L : Nat} {g : RawScale} {s : GSH.Sites.Scale}
    {R : Raw A g} {code : Code A M}
    {F : Almanac T R s code L Y}

variable {r : Level k} {N : r.System Z c} {area : Area k}
    {reserve : Nat} {letter : A} {clock : Dispatch.Clock D a}
    {b h : Nat} {Aux : Type}


open Dossier

structure LedgerBounds (p : Param) (h Θ : Nat) : Prop where
  near : 10^6≤h
  history : Bidding.horizon h+22≤p.hist
  radius : Bidding.horizon h+250≤p.L.R
  buffer : p.hist+12000≤Θ
  spare : Θ+(h+(23+2*Bidding.horizon h))≤p.L.k
  lifetime : 100*(2*stride h+p.L.R+100000+h+(33+h)+p.L.k+2)≤p.L.d
  height : 100*(p.hist+p.L.d+10000)≤p.L.H
  plate : 100*p.hist*100000000000≤p.B
  ports : PortPack.reserve p (PortPack.budget p (h+3) (Bidding.horizon h)) 100000000000≤p.B

namespace LedgerBounds
variable {Θ : Nat} (u : LedgerBounds p h Θ)
include u

theorem storage (e : Line C a) : Storage p e.scale.δ e.scale.g := by
  refine ⟨by have := u.history;omega,?_⟩
  rw [e.ratio,←Nat.mul_assoc,←Nat.mul_assoc,Nat.mul_div_cancel _ e.scale.gap]
  exact u.plate

theorem ranks (e : Line C a) : Ranks p e.scale.δ e.scale.g := by
  have a := u.history;have b := u.plate
  constructor <;>
    rw [e.ratio,←Nat.mul_assoc,Nat.mul_div_cancel _ e.scale.gap] <;> omega

theorem sized {F₀ : Almanac T R e.scale code L (Incidence.Record D M V b Aux)}
    {J : Dispatching F₀} {clock : Dispatch.Clock D a}
    (fin : F₀.Final) {l : Nat} (le : l≤h+3) :
    PortPack.Sized (J.ledgerAt lamp clock.coarse h) l := by
  refine ⟨fin,100000000000,Nat.le_refl _,?_⟩
  change PortPack.reserve p (PortPack.budget p l (Bidding.horizon h)) 100000000000≤p.B
  have := u.ports
  unfold PortPack.reserve PortPack.scope PortPack.budget at *
  omega

end LedgerBounds
end
end GSH.Fixture
