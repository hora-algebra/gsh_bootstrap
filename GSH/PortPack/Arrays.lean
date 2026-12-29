module

public import GSH.PortPack.Windows

@[expose] public section

/-! Lists offered to the signed table in any local coordinate system. -/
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

def move (U : Tables p) (δ : Int) (v : Past p) : Past p :=
  ⟨v.kind,U.channel.table.shift δ v.ref⟩

theorem row (U : Tables p) (δ : Int) (v : Past p) : RowsAt U δ (move U δ v) v := by
  change U.channel.table.store 0 (U.channel.table.store δ v.row)=_
  rw [GSH.Forecast.Table.store_twice,Int.add_zero]

theorem column (U : Tables p) (δ : Int) (v : Future p) :
    ColumnsAt U δ (U.channel.table.offer δ v) v := by
  rw [ColumnsAt,GSH.Forecast.Table.offer_twice,Int.add_zero]

def image {A B : Type} (P : A → Prop) (f : A → B) (x : B) := ∃ a, P a ∧ f a=x

def array (E : Ledger F) (t : Incidence.Program A M V D b Aux g.d)
    (m i : Nat) (h : Replacement p) (r : Nat) (δ : Int) : Solicits p where
  L v := (image (low F t m i) (fun z => move U δ z.row) v ∨
    image (raw F t m i) (fun j => move U δ (E.voice.row t j)) v) ∨
    image (Archive.deposited h r) (move U δ) v
  R v := image (low F t m i) (fun z => U.channel.table.offer δ z.column) v ∨
    image (raw F t m i) (fun j => U.channel.table.offer δ (E.voice.column t j)) v
  W := image (low F t m i) (fun z => z.saved.back z.kind (z.right-δ))
  Z := image (low F t m i) (fun z => z.saved.ahead z.kind (z.left-δ))
  prior := image (raw F t m i) (fun j => (j:Int)-δ)
  later := image (raw F t m i) (fun j => (j:Int)-δ)

theorem limited (E : Ledger F) (fin : F.Final)
    (ok : WellFormed L t) (ratio : s.δ≤k*s.g) (size : reserve p m k≤p.B)
    (i : Nat) (h : Replacement p) (r : Nat) (δ : Int) :
    (array E t m i h r δ).Limited := by
  have a := slots fin ok m i
  have b := sites F ok m i ratio
  have c := Archive.short h r
  unfold reserve at size
  refine ⟨⟨?_,?_,?_,?_⟩,?_,?_⟩
  · exact (((a.image _).or (b.image _)).or (c.image _)).mono size
  · exact ((a.image _).or (b.image _)).mono (by omega)
  · exact (a.image _).mono (by omega)
  · exact (a.image _).mono (by omega)
  · exact (b.image _).mono (by omega)
  · exact (b.image _).mono (by omega)

def vacant (p : Param) : Replacement p :=
  ⟨fun _ => none,none,none,fun _ => none⟩

end PortPack

end
end GSH.Mixed.Cold

