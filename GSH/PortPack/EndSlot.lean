module

public import GSH.PortStop.Receipt
public import GSH.Bidding.Range
public import GSH.Mixed.Live

@[expose] public section

/-! At most the final low declaration can fall outside the site-chart clock. -/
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


namespace PortPack

theorem through (fin : F.Final) (known : a.Known L t) :
    a.haltAt s≤F.stop t ∧ (a.output<headAt t → a.output≤F.stop t) := by
  have within := known.long.2.1
  have bound := known.halt F.space
  rw [fin]
  by_cases closed : ∃ v f, Closes L t v f
  · obtain ⟨u,f,e⟩ := closed
    let z := PortRef.mk (Basis.erase f) (headAt u) (endAt u f)
    have z₀ : z.Known L t :=
      Spot.here ⟨by rw [List.append_nil]; exact e.ending,Kind.active e.hard,e.valid⟩
    have endeq : z.output=headAt t := by
      rw [e.ending,head_advance]
      simp [z,headAt,endAt]
    rw [lastBound.last e s]
    change a.haltAt s≤z.haltAt s ∧ (a.output<headAt t → a.output≤z.haltAt s)
    by_cases same : a.output=z.output
    · exact ⟨Nat.le_of_eq (congrArg (fun a => a.haltAt s)
        (known.same z₀ F.length_pos same)),fun x => by omega⟩
    have le := known.apart z₀ (by omega)
    have := z₀.halt F.space
    omega
  rw [lastBound.whole _ closed]
  omega

theorem dead (fin : F.Final) (known : a.Known L t) (later : F.stop t≤a.atSlot s) :
    a.output=headAt t := by
  have bound := (through fin known).2
  have := known.long.2.1
  have := known.large F.space
  have := F.space.facts
  omega

end PortPack

end
end GSH.Mixed.Cold

