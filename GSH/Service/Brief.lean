module

public import GSH.Service.Earlier

@[expose] public section

/-!
The short-age branch of the right-only lookup. The known
integer z gives the exposed high position relative to the halt.
-/
set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Geom.Tape Avoider Dispatch PacketSpec
open scoped Classical
noncomputable section
variable {A M V H Y E : Type} {T : Action A M V} {p : Param}
    {s : GSH.Sites.Scale} {g : RawScale} {R : Raw A g}
    {C : Code A M} {L : Nat}
    {K : Dispatch.Service T p} {P : Pinning.Config E K.n K.τ}
open Incidence
variable {U : Beacon.Tables p} {n b : Nat} {D : Beacon.Ports U n} {Aux : Type}
namespace Almanac
variable (F : Almanac T R s C L (Record D M V b Aux)) (S : Station K P)
    {t t' : Incidence.Program A M V D b Aux g.d} {i j a : Nat}
    {m : PortRef A M V D b Aux g.d}
variable {I : Type} {num : Int}
    (reg : Pilot.Registry I num S.F.N) (step : Int)
    {d : Nat} {c j' : Nat} {l : S.tag} {o : V}

def shortOrigin (z : Int) (t : Incidence.Program A M V D b Aux g.d)
    (i j : Nat) (l : S.tag) :=
  ∃ c : Nat, (c:Int)=j+z ∧ i≤c ∧ c≤headAt t ∧ F.westAt S reg step t i c l

theorem short_arc (ready : West.Ready S s step) (z : Int) :
    Arc (F.shortOrigin S reg step z) :=
  Arc.families S.F.tags (fun l => (F.west_arc S reg step ready l).endOffset z)

theorem short_unique (ready : West.Ready S s step) (z : Int) :
    Earlier.Unique (F.shortOrigin S reg step z) := by
  rintro t i j k a b _ _ ⟨c,eq,_,_,wf,e⟩ ⟨c',eq',_,_,_,e'⟩
  obtain rfl : c=c' := by omega
  exact West.unique ready (F.measured _ wf) e e'

def shortAt (z : Int) :=
  Earlier.value (F.shortOrigin S reg step z)
    (fun t i j l => T.act (S.read l).1.claim (prod T (between t i j)))

theorem short_marked (ready : West.Ready S s step) (z : Int) :
    Marked (F.shortAt S reg step z) :=
  Earlier.marked (F.short_arc S reg step ready z)
    ((Arc.product T F.hm).map (fun m l => T.act (S.read l).1.claim m))
    (F.short_unique S reg step ready z)

theorem short_true {z : Int} (ready : West.Ready S s step)
    (wf : Tape.WellFormed L t) (brief : West.Names S reg step s (F.line t) c i l)
    (eq : (c:Int)=j+z) (le : i≤j) (endAt : c≤headAt t) :
    F.shortAt S reg step z t j=some (T.act (S.read l).1.claim (prod T (between t i j))) :=
  by
    unfold shortAt
    apply Earlier.known (a:=l) (t:=t) (p:=F.shortOrigin S reg step z)
      (F.short_unique S reg step ready z) _ le
    exact ⟨c,eq,brief.2.2.1,endAt,wf,brief⟩

end Almanac
end
end GSH.Mixed.Cold
