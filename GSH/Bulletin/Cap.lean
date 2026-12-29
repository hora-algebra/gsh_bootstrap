module

public import GSH.Bulletin.Channel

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

variable {S S₁ : RegisterState A M V D b Aux g.d}
    {cap : AuditCap A M (Record D M V b Aux) g.d}
    {X Y : Type}
namespace Bulletin
variable {f : Journal A M (Record D M V b Aux) g.d → Nat → Nat → X}
    {phi : AnswerKey p M V cap → Incidence.Program A M V D b Aux g.d →
      Incidence.Program A M V D b Aux g.d → Y}
    {w' : Journal A M (Record D M V b Aux) g.d}


variable {B : AuditCap A M (Record D M V b Aux) g.d}

abbrev Complete (B : AuditCap A M (Record D M V b Aux) g.d)
    (f : Journal A M (Record D M V b Aux) g.d → Nat → Nat → X) :=
  B.Reads3 (fun w x y => f (w++x++y) (headAt w) (headAt (w++x)))

theorem evaluate (e : Complete B f)
    (borrow : B.read w=B.read w')
    (west : B.read (Journal.plain x)=B.read (Journal.plain u))
    (east : B.read (Journal.plain y)=B.read (Journal.plain v)) :
    f (attach w (x++y)) (headAt w) (headAt w+headAt x)=
    f (attach w' (u++v)) (headAt w') (headAt w'+headAt u) := by
  have eq := e borrow west east
  simpa only [attach,plain_add,head_advance,plain_head,List.append_assoc] using eq

theorem select (J : Dispatching F) (E : Ledger F) (hv : Listed V) (arc : Arc f)
    (B : AuditCap A M (Record D M V b Aux) g.d) :
    ∃ cap, Covered J E cap ∧ fits cap f ∧ ∀ ⦃w v⦄, cap.read w=cap.read v → B.View w v := by
  obtain ⟨P,q⟩ := arc.marks
  obtain ⟨C,h,enough⟩ := Covered.exists J E hv (P.pair B.capture)
  refine ⟨C,h,?_,?_⟩
  · intro w v eq x y
    have z := congrFun (enough eq) (P.pair B.capture).nil
    change (P.pair B.capture).read w=(P.pair B.capture).read v at z
    rw [Capsule.pair_read,Capsule.pair_read] at z
    exact evaluate q (congrArg Prod.fst z) rfl rfl
  intro w v eq
  have z := congrFun (enough eq) (P.pair B.capture).nil
  change (P.pair B.capture).read w=(P.pair B.capture).read v at z
  rw [Capsule.pair_read,Capsule.pair_read,Capsule.capture_read,Capsule.capture_read] at z
  exact congrArg Prod.snd z

theorem bilateral (arc : Arc f) (cap : AuditCap A M (Record D M V b Aux) g.d)
    (e : AnswerKey p M V cap) : Bilateral (issue cap f e) := by
  obtain ⟨P,h⟩ := arc.marks
  obtain ⟨B,r⟩ := Journal.clear P
  exact ⟨B,fun _ _ _ _ a b =>
    congrArg (fun z => (e.1.2,e.2,z)) (evaluate h (w:=cap.specimen e.1.1) rfl (r a) (r b))⟩


end Bulletin

end
end GSH.Mixed.Cold

