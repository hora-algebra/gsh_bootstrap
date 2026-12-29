module

public import GSH.PortCharts.Offset
public import GSH.Mixed.Geom.GapV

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


namespace PortSignal

open Beacon PortPack Mix.Residues
variable {x₀ x₁ : Int} {v₀ : D.W.Raw} {j₀ : D.W.Mark} {s₀ : Fin n}

def trial (v₀ : D.W.Raw) (x₀ : Int) : Solicits p where
  L i := ¬Beacon.Signed U i (Future.place .singleV x₀)
  W e := ∀ t v Z, U.past (.last t v Z x₀) e
  R _ := False
  Z _ := False
  prior i := v₀.sees (x₀-i)
  later _ := False

theorem awarded (v : D.W.Raw) (x : Int) :
    (trial (D:=D) v x).left U x :=
  ⟨fun _ h => h,fun _ h => h⟩

theorem old {i j : Beacon.Past p} (e : RowsAt U 0 i j) (v : EqAt U 0 x₀ x₁) :
    (trial (D:=D) v₀ x₀).L i ↔ (trial (D:=D) v₀ x₁).L j :=
  not_congr (same_signed e (v.column _))

theorem weak {i j : Back p} (e : WAt U 0 i j) (v : EqAt U 0 x₀ x₁) :
    (trial (D:=D) v₀ x₀).W i ↔ (trial (D:=D) v₀ x₁).W j :=
  forall_congr' fun t => forall_congr' fun a => forall_congr' fun z =>
    (ItemAt.last (show EqAt U 0 t t by rw [EqAt.zero]) v a z).past e

theorem old_ok {i : Beacon.Past p} (v : A₀.left U x₀) (e : A₀.Old U 0 i) :
    (trial (D:=D) v₀ x₀).L i := by
  obtain ⟨j,h,u⟩ := e
  exact (old (D:=D) (v₀:=v₀) u (EqAt.zero.mpr rfl)).mp (v.1 _ h)

theorem weak_ok {i : Back p} (v : A₀.left U x₀)
    (e : ∃j, A₀.W j ∧ WAt U 0 j i) : (trial (D:=D) v₀ x₀).W i := by
  obtain ⟨j,h,u⟩ := e
  exact (weak (D:=D) (v₀:=v₀) u (EqAt.zero.mpr rfl)).mp (v.2 _ h)


structure Open (E : Ledger F) (l : Nat)
    (w : Journal A M (Record D M V b Aux) g.d) (r i : Nat)
    (h : Replacement p) (v₀ : D.W.Raw) (x₀ : Int) : Prop where
  ok : Almanac.permitted L w
  regular : F.RegularArrival w i
  kept : ∀ v, Archive.deposited h r v → (trial (D:=D) v₀ x₀).L v
  low : ∀ z : PortRef A M V D b Aux g.d, z.Known L (erase w) →
    z.output<i → block (F.changed w) i≤block (F.changed w) z.output+budget p l E.radius →
    (trial (D:=D) v₀ x₀).L z.row ∧ (trial (D:=D) v₀ x₀).W z.back
  here : v₀.sees (x₀-i)
  live : ∀ j, F.Prior l w i j → v₀.sees (x₀-j)
  settled : ∀ j, r≤j → F.Prior (capacity p) w i j →
    block (F.changed w) j+E.times.near<block (F.changed w) i →
      (trial (D:=D) v₀ x₀).L (E.voice.row (erase w) j)


end PortSignal

end
end GSH.Mixed.Cold

