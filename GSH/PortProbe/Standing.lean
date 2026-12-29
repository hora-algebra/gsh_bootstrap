module

public import GSH.PortEast.Offset
public import GSH.Bulletin.Agreement

@[expose] public section

/-! West guards at the early reading point use only the normalized earlier
rows, the installed history, and angular observations at earlier visits. -/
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
open PortPack
variable {x₀ x₁ : Int}

def trial (ω : Incidence.Opening D V) (x₀ : Int) : Solicits p where
  L i := ¬Beacon.Signed U i (Future.place (.lowU ω.u) x₀)
  W e := (∀ d, U.past (.first x₀ ω.weak d) e) ∧
      (∀ b v Z, U.past (.pair x₀ b ω.weak v Z) e)
  R _ := False
  Z _ := False
  prior i := ω.pilot.sees (x₀-i)
  later _ := False

theorem wants (ω : Incidence.Opening D V) (x₀ : Int) :
    (trial ω x₀).Wants x₀ ω := ⟨fun _ h => h,fun _ h => h,fun _ h => h⟩

theorem old {i j : Beacon.Past p} (e : RowsAt U 0 i j) (v : EqAt U 0 x₀ x₁) :
    (trial ω x₀).L i ↔ (trial ω x₁).L j :=
  not_congr (same_signed e (v.column _))

theorem weak {i j : Back p} (e : WAt U 0 i j) (v : EqAt U 0 x₀ x₁) :
    (trial ω x₀).W i ↔ (trial ω x₁).W j := by
  apply and_congr
  · exact forall_congr' fun d =>
      (ItemAt.first v (show EqAt U 0 d d by rw [EqAt.zero]) ω.weak).past e
  exact forall_congr' fun b => forall_congr' fun t => forall_congr' fun z =>
    (ItemAt.pair v (show EqAt U 0 b b by rw [EqAt.zero]) ω.weak t z).past e

theorem old_ok {i : Beacon.Past p} (v : A₀.Wants x₀ ω) (e : A₀.Old U 0 i) :
    (trial ω x₀).L i := by
  obtain ⟨j,h,u⟩ := e
  exact (old u (EqAt.zero.mpr rfl)).mp (v.ordinary _ h)

theorem weak_ok {i : Back p} (v : A₀.Wants x₀ ω)
    (e : ∃j, A₀.W j ∧ WAt U 0 j i) : (trial ω x₀).W i := by
  obtain ⟨j,h,u⟩ := e
  exact (weak u (EqAt.zero.mpr rfl)).mp (v.weak _ h)

structure Standing (E : Ledger F) (l : Nat)
    (w : Journal A M (Record D M V b Aux) g.d)
    (r i : Nat) (h : Replacement p) (ω : Incidence.Opening D V) (x₀ : Int) : Prop where
  ok : Almanac.permitted L w
  kept : ∀ v, Archive.deposited h r v → (trial ω x₀).L v
  low : ∀ z : PortRef A M V D b Aux g.d, z.Known L (erase w) →
    z.output<i → block (F.changed w) i≤block (F.changed w) z.output+budget p l E.radius →
    (trial ω x₀).L z.row ∧ (trial ω x₀).W z.back
  live : ∀ j, F.Prior l w i j → ω.pilot.sees (x₀-j)
  settled : ∀ j, r≤j → F.Prior (capacity p) w i j →
    block (F.changed w) j+E.times.near<block (F.changed w) i →
    (trial ω x₀).L (E.voice.row (erase w) j)

def Permit (E : Ledger F) (l : Nat)
    (w : Journal A M (Record D M V b Aux) g.d)
    (r k : Nat) (h : Replacement p) (ω : Incidence.Opening D V) :=
  Standing E l w r k h ω (k-100*(s.δ:Int))


end PortProbe
end
end GSH.Mixed.Cold

