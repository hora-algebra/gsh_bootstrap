module

public import GSH.PortLists.Singles
public import GSH.Mixed.Value
public import GSH.Mixed.RoadAim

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
namespace Dossier
variable {S S₁ : RegisterState A M V D b Aux g.d}

variable {v₀ v₁ v₂ : V}
  {X : RegisterState A M V D b Aux g.d}
  {m₀ : Mandate p M V}
  {base : Journal A M (Record D M V b Aux) g.d}


theorem through (t : Incidence.Program A M V D b Aux g.d)
    (laws : Laws T) (lo : i≤k) (hi : k≤j) :
    T.mul (Ordered T t i k) (Ordered T t k j)=Ordered T t i j := by
  rw [Ordered,Ordered,Ordered,←prod_append laws]
  have y := List.take_append_drop k (t.take j)
  rw [List.take_take,Nat.min_eq_left hi] at y
  by_cases l : k≤t.length
  · have eq : i≤(t.take k).length := by rw [List.length_take];omega
    apply congrArg (prod T)
    rw [←List.drop_append_of_le_length eq,y]
  rw [List.take_of_length_le (by omega),List.take_of_length_le (by omega),
    List.drop_eq_nil_of_le (Nat.le_of_not_ge l),List.append_nil]

theorem applied (t : Incidence.Program A M V D b Aux g.d)
    (laws : Laws T) (lo : i≤j) (v : V) :
    T.act (T.act v (prod T (t.take i))) (Ordered T t i j)=
      T.act v (prod T (t.take j)) := by
  rw [T.action]
  exact congrArg (T.act v) (show T.mul (Ordered T t 0 i) (Ordered T t i j)=Ordered T t 0 j from
    through t laws (Nat.zero_le _) lo)

namespace Arrived
variable (e : Arrived J E S t)
include e

theorem gapAt (u : FirstGap t i) :
    index (erase (S.script t)) (S.position t i)=(erase S.past).length+i := by
  rw [position,e.local (bounds S.past t i).1,local_point _ u]

theorem before (i₀ : FirstGap t i) (k₀ : FirstGap t k) :
    between (erase (S.script t)) (S.position t i) (S.position t k)=
      (t.take k).drop i := by
  rw [between,e.gapAt i₀,e.gapAt k₀,write_erase,List.take_append,
    List.take_of_length_le (Nat.le_add_right _ _),Nat.add_sub_cancel_left,
    ←List.drop_drop,List.drop_left]

end Arrived


end Dossier
end
end GSH.Mixed.Cold

