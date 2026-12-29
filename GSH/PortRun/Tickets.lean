module

public import GSH.PortScale.Resolved
public import GSH.Founding.Bulletins
public import GSH.Mixed.VComplete
public import GSH.PortBridge.Price

@[expose] public section

set_option autoImplicit false
namespace GSH.Founding
open GSH.Avoider GSH.Mix.Residues
open Mixed Mixed.PacketSpec Mixed.Cold GSH.Dispatch Terminal GSH.Necklaces
open scoped Classical
noncomputable section
variable {A M V E X : Type} {T : Action A M V} {p : Param}
    {U : Beacon.Tables p} {n : Nat} {D : Beacon.Ports U n}
    {K : Service T p} {G : Pinning.Config E K.n K.τ} {S : Station K G}
    {L : Orbit.Lamp A} {a : Orbit.Factors L} {clock : Clock D a}
    {C : Equipment S D L.Q} {μ : Fixture.Products M}

open Geom GSH.Recall GSH.Incidence Hot Bulletin
variable {Aux : Type} {g : RawScale} {R : Raw A g}
    {s : GSH.Sites.Scale} {code : Code A M} {length b l d : Nat}
    {F : Almanac T R s code length (Record D M V b Aux)}
    {J : Dispatching F} {E₁ : Ledger F}


open GSH.Fixture Dossier
variable {r : Roll D A M V Aux b g.d}
    {B : Orbit.Lamp A} {Z : D.E.Coarse B.k} {W : Lens}
    {m : Nat}

structure LowSetup (J : Dispatching F) (E₁ : Ledger F) (W : Lens)
    (B : Orbit.Lamp A) (Z : D.E.Coarse B.k) (l m : Nat) : Prop where
  terms : PortRight.Conditions J E₁ W B Z l
  limits : PortFront.Limits J E₁ B
  sized : PortPack.Sized E₁ l
  ranks : Ranks p s.δ s.g
  rates : 4*(E₁.times.near+23)≤E₁.radius
  buffer : 100*(vWindow E₁+1)≤p.L.d
  fresh : J.minV≤m
  enough : E₁.times.near+E₁.times.delay≤m
  room : p.L.d+23≤E₁.times.terminal
  later : PortRight.Forward E₁
  lots : 100*(m+3)+3000<p.L.d
  causal : PortPack.Causal E₁

variable {P I : Type}
    {Q' : Inquiry (Geom.Symbol A M (Record D M V b Aux) g.d) I V}
    {read : Q'.Reader}

structure Ticketed (J : Dispatching F) (E₁ : Ledger F) (W : Lens)
    (B : Orbit.Lamp A) (Z : D.E.Coarse B.k) (l : Nat)
    (read : Q'.Reader) (ask : Wake.Request read P) : Prop where
  valid : HighGate.Interprets J E₁ read (Wake.port length read ask).gate
  abundant : ∃ forms : Forms D read, Trades J E₁ W B Z l forms ask ∧
    forms.Plenty length (fun ω z => {ω with now:=z})

end
end GSH.Founding

