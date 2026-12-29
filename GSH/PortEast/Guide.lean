module

public import GSH.PortWest.Upstream
public import GSH.Mixed.Equipped

@[expose] public section

/-! Transfer of future tests after the output. The common suffix
anchor may start slightly later, or earlier by a long pure interval. -/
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

open GSH.Beacon
variable {w' : Journal A M (Record D M V b Aux) g.d}
variable {a' z' : PortRef A M V D b Aux g.d} {i' j' k' : Nat}

structure Landing (F : Almanac T R s C L (Record D M V b Aux))
    (w : Journal A M (Record D M V b Aux) g.d)
    (t : Incidence.Program A M V D b Aux g.d) (r i l k : Nat) : Prop where
  later : Late F (erase w) t l k
  pending : Cold.Pending w r
  early : r≤i
  enough : l≤i+10*g.d
  old : pay F w i≤pay F w l+500*s.δ
  whole : ∀ z : PortRef A M V D b Aux g.d, z.Known L (erase w) →
    i<z.output → l<z.output

namespace Landing
variable (e : Landing F w t r i l k)
include e

theorem cover (eq : j+k=j'+l) (le : l≤j) (near : close F w m i j) :
    distance ((F.line t).clock s.δ k) ((F.line t).clock s.δ j') (scope m*s.δ) := by
  have f := e.later.symm.discrepancy eq.symm (by omega)
  have pri := (F.line t).ordered s.δ (show k≤j' by omega)
  have e₀ := e.old
  have := stretch m s.δ
  unfold close pay distance at near
  unfold pay at e₀
  unfold distance
  omega

theorem marked (known : z.Known L (erase w)) (late : i<z.output)
    (near : close F w m i (z.atSlot s)) :
    ∃ z', low F t m k z' ∧ PortRef.Same ((l:Int)-k) z' z := by
  have early := e.whole z known late
  obtain ⟨z',read,shift⟩ := e.later.known known early
  have := known.large F.space
  have := read.large F.space
  have := e.later.start known early
  have key := shift.output
  have order : l≤z.atSlot s := by omega
  have aligned : z.atSlot s+k=z'.atSlot s+l := by omega
  exact ⟨z',⟨read,e.cover aligned order near⟩,shift.symm.same⟩

end Landing

end PortPack

end
end GSH.Mixed.Cold

