module

public import GSH.PortPack.EndSlot

@[expose] public section

/-! A low offer pays for every recorded declaration and every live site
in a centered cost interval. The chart need not yet have chosen its visits. -/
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

def scope (m : Nat) := 1000*(m+10)

def reserve (p : Param) (m z : Nat) :=
  2*scope m+2+(2*(scope m*z)+1)+(capacity p+1)*100

def low (F : Almanac T R s C L (Record D M V b Aux))
    (t : Incidence.Program A M V D b Aux g.d)
    (m i : Nat) (a : PortRef A M V D b Aux g.d) :=
  a.Known L t ∧ distance ((F.line t).clock s.δ i) (bill F t a.output) (scope m*s.δ)

def raw (F : Almanac T R s C L (Record D M V b Aux))
    (t : Incidence.Program A M V D b Aux g.d)
    (m i j : Nat) :=
  Alive (F.line t) j ∧ distance ((F.line t).clock s.δ i)
    ((F.line t).clock s.δ j) (scope m*s.δ)

theorem slots (fin : F.Final) (ok : WellFormed L t) (m i : Nat) :
    Mix.Small (low F t m i) (2*scope m+2) := by
  have e : Mix.Small (fun a : PortRef A M V D b Aux g.d =>
      a.Known L t ∧ F.stop t≤a.atSlot s) 1 := by
    apply Mix.Small.unique
    rintro a c ⟨x,u⟩ ⟨y,v⟩
    exact x.same y F.length_pos ((dead fin x u).trans (dead fin y v).symm)
  apply ((slotSize (i:=(F.line t).clock s.δ i) (r:=scope m) F ok F.length_pos).or e).implies
  rintro a ⟨x,u⟩
  by_cases b : a.atSlot s<F.stop t
  · exact .inl ⟨⟨x,b⟩,u⟩
  exact .inr ⟨x,Nat.le_of_not_gt b⟩

theorem sites (F : Almanac T R s C L (Record D M V b Aux))
    (ok : WellFormed L t) (m i : Nat) (ratio : s.δ≤k*s.g) :
    Mix.Small (raw F t m i) (2*(scope m*k)+1) := aliveSize (F.measured t ok) ratio

end PortPack

end
end GSH.Mixed.Cold

