module

public import GSH.PortRun.Tickets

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

theorem earlier (ready : PortPack.Sized E₁ (l+3)) : PortPack.Sized E₁ l := by
  obtain ⟨fin,k,broad,room⟩ := ready
  refine ⟨fin,k,broad,?_⟩
  have first : PortPack.scope (PortPack.budget p l E₁.radius)≤
      PortPack.scope (PortPack.budget p (l+3) E₁.radius) := by
    unfold PortPack.scope PortPack.budget;omega
  have := Nat.mul_le_mul_right k first
  unfold PortPack.reserve at *
  omega

theorem types (op : Operating J E₁) : Ranks p s.δ s.g := by
  obtain ⟨lo,hi⟩ := op.size
  have t := Nat.mul_le_mul_right s.δ lo
  have := s.large
  have := s.enough
  constructor
  · apply Nat.le_trans _ hi
    rw [Nat.le_div_iff_mul_le s.gap,Nat.add_mul]
    have := Nat.div_mul_le_self (301*s.δ) s.g
    omega
  apply Nat.le_trans _ hi
  rw [Nat.le_div_iff_mul_le s.gap,Nat.add_mul]
  have := Nat.div_mul_le_self (2001*s.δ) s.g
  omega

end
end GSH.Founding

