module

public import GSH.Mixed.Range

@[expose] public section

set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Geom.Tape Avoider GSH.Recall
open scoped Classical
noncomputable section
variable {α β M D V : Type} {d L : Nat} {g : RawScale} {s : GSH.Sites.Scale}

open GSH.Incidence GSH.Mixed.PacketSpec
variable {p : Param} {U : GSH.Beacon.Tables p} {n b : Nat}
  {D₀ : GSH.Beacon.Ports U n} {Aux : Type}
  {T : Action α M V} {R : Raw α g} {C : Code α M}
  {F : Almanac T R s C L (Record D₀ M V b Aux)}
  {w v : Journal α M (Record D₀ M V b Aux) g.d}
  {a c z : PortRef α M V D₀ b Aux g.d}
  {i j k q r m : Nat}

open Journal Hot
variable {t t' x y : Incidence.Program α M V D₀ b Aux g.d}

variable {J : Dispatching F} {E : Ledger F} {A : AuditCap α M (Record D₀ M V b Aux) g.d}
    {u : Start p M V} {o : Ticket p M V} {d₀ : Bid p M V}
namespace Dispatching
variable (J)

def Generated (o : Ticket p M V) :=
  (∃ u : Start p M V, u.ticket=some o) ∨ Reachable J.all (some o)

theorem bound (F : Almanac T R s C L D) :
    ∀ w, Almanac.permitted L w → (F.changed w).bound≤headAt w+1 :=
  fun w e => by simpa only [Almanac.changed,route,erase_head] using! F.within _ e

def SameAim (w v : Journal α M (Record D₀ M V b Aux) g.d) (o : Ticket p M V) :=
  PairRead (fun w i j => Almanac.permitted L w ∧ o.plan.aim.Moves (F.changed w) s.δ i j) w v ∧
  SingleRead (fun w i => Almanac.permitted L w ∧ o.plan.aim.Closes (F.changed w) i) w v

theorem sameAim (F : Almanac T R s C L (Record D₀ M V b Aux))
    (o : Ticket p M V) : Recallable (fun w v => SameAim (F:=F) w v o) :=
  (F.recorded.go o.plan.aim).recall.and (F.recorded.stop o.plan.aim (bound F)).recall

theorem possibly (F : Almanac T R s C L (Record D₀ M V b Aux))
    (v : Option (Ticket p M V)) :
    Recallable (fun w w' => ∀ o, v=some o → SameAim (F:=F) w w' o) := by
  cases v with
  | none =>
    refine ⟨Capsule.still _,?_⟩
    intro _ _ _ o e
    contradiction
  | some a =>
    apply (sameAim F a).strengthen
    intro w v k o eq
    exact Option.some.inj eq ▸ k

theorem generated (hv : Listed V) :
    Recallable (fun w w' => ∀ o, J.Generated o → SameAim (F:=F) w w' o) := by
  have a := Recallable.forAll (Z:=fun x w v => ∀ o, Start.ticket x=some o →
     SameAim (F:=F) w v o) (Start.listed p F.hm hv) (fun u => possibly F u.ticket)
  have b := Recallable.forAll (Z:=fun x w v => ∀ o, x.val=some o →
     SameAim (F:=F) w v o) J.all_arc.reachable (fun t => possibly F t.val)
  apply (a.and b).strengthen
  intro w v k o e
  rcases e with ⟨u,h⟩|r
  · exact k.1 u o h
  exact k.2 ⟨_,r⟩ o rfl

end Dispatching
end
end GSH.Mixed.Cold

