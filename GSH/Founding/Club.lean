module

public import GSH.Founding.Board
public import GSH.Founding.Ledger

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
variable {H : Type} (F : Almanac T R s code length (Record D M V b Aux))
    (E₀ : Terminal.Early L C)
    (table : Record D M V b Aux → Intervals.Table s S)
    (ν : Int) (pos : 0<E₀.horizon) (west : West.Ready S s E₀.step) (laws : Laws T) (base : Nat)

def club (B : Board K H (Record D M V b Aux) g.d) (ok : F.Prompt S B) :
    Dispatching F where
  E := E
  I := S.tag
  H := H
  K := K
  P := G
  S := S
  B := B
  num := E₀.num
  reg := E₀.reg
  step := E₀.step
  ready := west
  prompt := ok
  minV := base

theorem club_eq {B₀ B₁ : Board K H (Record D M V b Aux) g.d}
    (ok₀ : F.Prompt S B₀) (ok₁ : F.Prompt S B₁) (h : B₀=B₁) :
    club F E₀ west base B₀ ok₀ = club F E₀ west base B₁ ok₁ := by
  cases h
  rfl

def earlyTeam : Dispatching F :=
  club F E₀ west base (Startup.board F E₀ table ν pos)
    (Almanac.SmoothPrompt.prompt (Startup.prompt (F:=F) E₀ table ν pos laws))

theorem projected_team (h : 2*g.d≤Startup.len E₀) :
    let J₀ := earlyTeam F E₀ table ν pos west laws base
    (reset F).Prompt J₀.S J₀.B :=
  projected F E₀ table ν pos h laws

theorem earlyTeam_eq (h : 2*g.d≤Startup.len E₀) :
    earlyTeam (reset F) E₀ table ν pos west laws base =
    clone (earlyTeam F E₀ table ν pos west laws base)
      (projected_team F E₀ table ν pos west laws base h) := by
  exact club_eq (reset F) E₀ west base
    (Almanac.SmoothPrompt.prompt (Startup.prompt (F:=reset F) E₀ table ν pos laws))
    (projected F E₀ table ν pos h laws) (restored F E₀ table ν pos h)

end
end GSH.Founding
