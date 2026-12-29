module

public import GSH.PortIssue.Forced
public import GSH.Bidding.Admitted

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


namespace Archive
def entrance (r : Nat) (f : Field p) : Beacon.Past p :=
  Beacon.Past.stored (f.row.shift (-(r:Int)))

theorem signifies (r : Nat) (f : Field p) (z : Beacon.Future p) :
    Beacon.Signed U (entrance r f) z ↔
      U.channel.table.signed f.row.reveal (U.channel.table.offer r z) := by
  let T := U.channel.table
  have b := T.moved f.row.reveal (T.offer r z) (-(r:Int))
  rw [T.offer_twice,show (r:Int)+(-(r:Int))=0 by omega] at b
  have c := T.moved (T.store (-(r:Int)) f.row.reveal) z 0
  rw [T.store_twice,Int.add_zero] at c
  rw [entrance,Beacon.Past.storedRow,Row.shifted U.channel]
  exact c.symm.trans b

def deposited (h : Replacement p) (r : Nat) (v : Beacon.Past p) :=
  ∃ e f, retained h e f ∧ e≤capacity p ∧ entrance r f=v

theorem short (h : Replacement p) (r : Nat) :
    Mix.Small (deposited h r) ((capacity p+1)*100) := by
  have nums : Mix.Small (fun i => i≤capacity p) (capacity p+1) := by
    refine ⟨List.range (capacity p+1),by simp,fun i e => List.mem_range.mpr (by omega)⟩
  have rows := nums.bind (n:=100) (r:=retained h) (fun e _ => small h e)
  apply (rows.image (entrance r)).implies
  rintro v ⟨e,f,hf,l,rfl⟩
  exact ⟨f,⟨e,l,hf⟩,rfl⟩

end Archive

end
end GSH.Mixed.Cold

