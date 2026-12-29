module

public import GSH.Mixed.Geom.LedgerBounds

@[expose] public section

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
namespace LedgerBounds
variable {Θ : Nat} (u : LedgerBounds p h Θ)
include u

theorem wait : 2*(h+(23+2*Bidding.horizon h))≤p.L.H := by
  have := u.height;have := u.lifetime;have := u.spare;omega

theorem mature : 2*(p.L.d+23+h+1)≤p.L.H := by
  have := u.height;have := u.lifetime;omega

theorem fast : wireLead p≤5*((p.L.H+1)/2) := by
  unfold wireLead leadCost
  have := u.height;omega

theorem fee : 245+wireLead p≤100*p.L.H := by
  unfold wireLead leadCost
  have := u.height;omega

theorem age : p.L.d+100≤p.L.H := by have := u.height;omega

theorem long : 121≤p.L.H := by have := u.height;omega

theorem weak : Bidding.horizon h+1≤p.hist := by have := u.history;omega

theorem retained : p.hist≤p.L.H := by have := u.height;omega

theorem hold : p.hist≤p.L.k := by have := u.spare;have := u.buffer;omega

theorem high : p.L.k≤(p.L.H+1)/2 := by have := u.lifetime;have := u.height;omega

theorem early : h+(23+2*Bidding.horizon h)≤p.L.k := by have := u.spare;omega

theorem low : h+(23+2*Bidding.horizon h)≤(p.L.H+1)/2 := by have := u.wait;omega

theorem enough : 100*(p.L.k+3)+3000<p.L.d := by have := u.lifetime;omega

variable {F₀ : Almanac T R s code L (Incidence.Record D M V b Aux)}
    {J₀ : Dispatching F₀}

theorem rates : 100*(vWindow (J₀.ledgerAt lamp clock.coarse h)+1)≤p.L.d := by
  change 100*(2*stride h+(p.L.R+100000+h+(33+h)+p.L.k)+1+1)≤p.L.d
  have := u.lifetime;omega

theorem HH (op : Operating J₀ (J₀.ledgerAt lamp clock.coarse h))
    (fin : F₀.Final) (hv : Listed V) :
    HHSetup J₀ (J₀.ledgerAt lamp clock.coarse h) Θ :=
  ⟨op,fin,hv,clockPace h,u.buffer,by have := u.spare;omega⟩

omit u in
theorem types (_u : LedgerBounds p h Θ) (laws : Laws T) :
    PortFront.Safety (J₀.ledgerAt lamp clock.coarse h) h (B:=lamp) clock.coarse :=
  ⟨laws,Archive.typed (prompt:=J₀.prompt) rfl,rfl⟩

end LedgerBounds
end
end GSH.Fixture
