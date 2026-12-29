module

public import GSH.Founding.Club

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
variable (F : Almanac T R s code length (Record D M V b Aux))
    (E₀ : Terminal.Early L C)
    (table : Record D M V b Aux → Intervals.Table s S)
    (ν : Int) (pos : 0<E₀.horizon) (west : West.Ready S s E₀.step) (laws : Laws T) (base : Nat)
    (Z : D.E.Coarse L.k) (near : Nat) (r : Roll D A M V Aux b g.d)

theorem unchanged (h : 2*g.d≤Startup.len E₀) :
    let J₀ := earlyTeam (reset F) E₀ table ν pos west laws base
    let J₁ := earlyTeam F E₀ table ν pos west laws base
    (J₀.press (J₀.ledgerAt L Z near) r.cap r.form).agenda =
    (J₁.press (J₁.ledgerAt L Z near) r.cap r.form).agenda := by
  dsimp only
  rw [earlyTeam_eq F E₀ table ν pos west laws base h]
  exact cloned_agenda _ _ _ _ _ _

theorem still_valid (h : 2*g.d≤Startup.len E₀) :
    let J₀ := earlyTeam (reset F) E₀ table ν pos west laws base
    let J₁ := earlyTeam F E₀ table ν pos west laws base
    Roll.Valid (F:=reset F) r J₀ (J₀.ledgerAt L Z near) l →
    Roll.Valid r J₁ (J₁.ledgerAt L Z near) l := by
  dsimp only
  rw [earlyTeam_eq F E₀ table ν pos west laws base h]
  exact cloned_valid _ _ _ _ _

end
end GSH.Founding
