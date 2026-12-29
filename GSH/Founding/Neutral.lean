module

public import GSH.Founding.Bulletins
public import GSH.Mixed.LedgerAt
public import GSH.Bridging.Team
public import GSH.Mixed.Geom.EarlyArea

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
variable {Y H : Type} {F₀ : Almanac T R s code length Y}

/-- The free sizes in the raw layout can all be reset, keeping the alphabet
of the erased record unchanged. -/
def basic (d : Nat) (hd : 0<d) : RawScale where
  d := d
  base := 10*d+1
  turns := 1
  G := 10000*(10*d+1)*d
  positive := hd
  thick := by omega
  room := Nat.le_refl _

def minimal (d : Nat) (hd : 0<d) (letter : A) (phase : Nat → High.Line A → Nat) :
    Raw A (basic d hd) where
  letter := letter
  phase := phase
  positive := Nat.zero_lt_succ 0
  top n := n/(10*d+1)
  lower n := Nat.div_mul_le_self ..
  upper n := by
    have h := Nat.lt_mul_div_succ n (show 0<10*d+1 by omega)
    rw [Nat.mul_comm] at h
    exact Nat.lt_of_lt_of_le h (Nat.mul_le_mul_right _ (by omega))
  hard _ _ _ := False

abbrev model (R : Raw A g) := minimal g.d g.positive R.letter R.phase

def reset (F₀ : Almanac T R s code length Y) : Almanac T (model R) s code length Y where
  space := F₀.space
  ha := F₀.ha
  hm := F₀.hm
  hd := F₀.hd
  P := F₀.P
  o := F₀.o
  residue := F₀.residue
  stop := F₀.stop
  within := F₀.within
  limit := F₀.limit

theorem same_line (F₀ : Almanac T R s code length Y) :
    (reset F₀).line = F₀.line := rfl

theorem same_chart (F₀ : Almanac T R s code length Y) :
    (reset F₀).chart = F₀.chart := rfl

end
end GSH.Founding
