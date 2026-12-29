module

public import GSH.PortProbe.Visible

@[expose] public section

set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Geom.Tape Avoider GSH.Recall GSH.Incidence GSH.Mixed.PacketSpec
open scoped Classical
noncomputable section
variable {A M V Aux : Type} {g : RawScale} {R : Raw A g}
    {C : Code A M} {s : GSH.Sites.Scale} {L n b : Nat}
    {p : Param} {U : GSH.Beacon.Tables p} {D : GSH.Beacon.Ports U n}
    {T : Action A M V}
    {F : Almanac T R s C L (Record D M V b Aux)}
    {J : Dispatching F} {E : Ledger F}
    {a c z : PortRef A M V D b Aux g.d}
    {t t' x y v u : Incidence.Program A M V D b Aux g.d}
    {w : Journal A M (Record D M V b Aux) g.d}
    {i j k l m r q : Nat}
    {d : Bid p M V} {o : Ticket p M V}

open Journal Hot

open GSH.Bidding
variable {S S₁ : RegisterState A M V D b Aux g.d}
    {A₀ A₁ : Solicits p} {δ δ' : Int}
    {h : Replacement p} {m₀ : Mandate p M V}
    {B : GSH.Orbit.Lamp A} {Z : D.E.Coarse B.k}
    {W : Lens} {y₀ q₀ r₀ : Int} {brief : Option Int}
    {cut : Nat} {t₀ : Int}


namespace PortProbe
open GSH.Beacon
variable {ω : Incidence.Opening D V}

abbrev Survey (D : Ports U n) (V : Type) := Replacement p → Incidence.Opening D V → Prop

theorem listed (D : Ports U n) (hv : Listed V) : Listed (Survey D V) :=
  Cold.arrows (replacement p) (Cold.arrows (Incidence.Opening.listed D hv) props)

theorem observe (E : Ledger F) (l : Nat) (hv : Listed V) : Arc (Permit E l) := by
  apply Arc.families (replacement p)
  intro h
  apply Arc.families (Incidence.Opening.listed D hv)
  intro ω
  have fact := (((kept (s:=s) h ω).two
    (slots F (PortPack.budget p l E.radius) ω).right And).two
    (watch F l ω).right And).two (active E ω) And
  apply fact.iff
  intro w r k _ _
  constructor
  · rintro ⟨⟨⟨one,ok,two⟩,_,three⟩,_,four⟩
    exact ⟨ok,one,two,three,four⟩
  intro e
  exact ⟨⟨⟨e.kept,e.ok,e.low⟩,e.ok,e.live⟩,e.ok,e.settled⟩


end PortProbe
end
end GSH.Mixed.Cold

