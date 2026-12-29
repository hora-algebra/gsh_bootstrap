module

public import GSH.Service.Origin

@[expose] public section

/-!
Locate the entrance and its halt via one active declaration.
The returned value includes every multiplicative step up to the
halt. It does not include hypothetical numerical updates along
the method used to identify the nominal source.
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

def vData (t : Incidence.Program A M V D b Aux g.d) (j : Nat) :=
  (Earlier.value (fun t i j x => PortRef.Till x s L t i j)
    (fun t i _ x => F.vAt S reg step x.val.payload t i) t j).join

include F in
theorem till_unique :
    Earlier.Unique (fun (t : Incidence.Program A M V D b Aux g.d) i j x =>
      PortRef.Till x s L t i j) := by
  rintro t i k j x y _ _ ⟨a,p,rfl⟩ ⟨b,q,rfl⟩
  obtain ⟨rfl,rfl⟩ := Spot.sameend p q F.length_pos
  exact ⟨rfl,rfl⟩

theorem v_marked (ready : West.Ready S s step) :
    Marked (F.vData S reg step) := by
  have all := Basis.listed g.d F.ha F.hm F.hd
  have u : Arc (fun t i j x => PortRef.Till x s L
      (t : Incidence.Program A M V D b Aux g.d) i j) :=
    Arc.families all (fun x => PortRef.till_arc x F.space F.ha F.hm F.hd)
  have v : Arc (fun t i (_ : Nat) (x : PortData A M V D b Aux g.d) =>
      F.vAt S reg step x.val.payload t i) :=
    Arc.families all (fun x => (F.vAt_marked S reg step ready x.val.payload).left)
  exact (Earlier.marked u v F.till_unique).map Option.join

theorem v_known (h : m.Known L t) :
    F.vData S reg step t m.output=F.vAt S reg step m.saved t (m.haltAt s) := by
  have e := Earlier.known (t:=t) (a:=m.data) (i:=m.haltAt s) (j:=m.output)
    (p:=fun t i j x => PortRef.Till x s L t i j)
    F.till_unique (fun t i _ x => F.vAt S reg step x.val.payload t i)
    (h.halt F.space).2 ⟨m.input,h,rfl⟩
  rw [vData,e]
  rfl

end Almanac
end
end GSH.Mixed.Cold
