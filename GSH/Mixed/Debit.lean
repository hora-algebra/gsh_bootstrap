module

public import GSH.Mixed.HighSource
public import GSH.Service.Announced
public import GSH.Service.Both

@[expose] public section

/-!
Transport of the incoming debit into a frame's output gap.
The product includes every administrative stamp beginning at
the halt. A terminal or a later application consumes all the
subsequent steps. The designated input is read at the opening,
including in an unlike pair whose closing may be far later.
-/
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

open GSH.Dispatch Journal
variable {H E : Type} {K : Dispatch.Service T p}
    {P : Pinning.Config E K.n K.τ}
    {S : Station K P} {I : Type} {num step : Int}
    {reg : Pilot.Registry I num S.F.N}
    {t t' : Incidence.Program α M V D₀ b Aux g.d}

namespace Almanac
variable (F) (S : Station K P) (reg : Pilot.Registry I num S.F.N) (step : Int)

def incoming (d : PortData α M V D₀ b Aux g.d)
    (t : Incidence.Program α M V D₀ b Aux g.d) (i : Nat) :=
  if d.val.kind.left then d.val.payload.left.claim else
    (F.vData S reg step t i).getD T.zero

def debit (t : Incidence.Program α M V D₀ b Aux g.d) (j : Nat) :=
  (Earlier.value (fun t i j x => PortRef.Till x s L t i j)
    (fun t i j x => T.act (F.incoming S reg step x t j) (prod T (between t i j))) t j).getD T.zero

theorem debit_marked (ready : West.Ready S s step) : Marked (F.debit S reg step) := by
  have all := Basis.listed g.d F.ha F.hm F.hd
  have u : Arc (fun t i j x => PortRef.Till x s L
      (t : Incidence.Program α M V D₀ b Aux g.d) i j) :=
    Arc.families all (fun x => PortRef.till_arc x F.space F.ha F.hm F.hd)
  have v : Arc (fun t i j (x : PortData α M V D₀ b Aux g.d) =>
      T.act (F.incoming S reg step x t j) (prod T (between t i j))) :=
    (F.v_marked S reg step ready).right.two (Arc.product T F.hm)
      (fun o m (x : PortData α M V D₀ b Aux g.d) => T.act
        (if x.val.kind.left then x.val.payload.left.claim else o.getD T.zero) m)
  exact (Earlier.marked u v F.till_unique).map (fun a => a.getD T.zero)

theorem debit_known (h : a.Known L t) :
    F.debit S reg step t a.output=T.act (F.incoming S reg step a.data t a.output)
      (prod T (between t (a.haltAt s) a.output)) := by
  have x := Earlier.known (t:=t) (a:=a.data) (i:=a.haltAt s) (j:=a.output)
    (p:=fun t i j x => PortRef.Till x s L t i j)
    F.till_unique
    (fun t i j x => T.act (F.incoming S reg step x t j) (prod T (between t i j)))
    (h.halt F.space).2 ⟨a.input,h,rfl⟩
  rw [debit,x]
  rfl

theorem effective (h : a.Known L t) (left : a.kind.left) :
    F.debit S reg step t a.output=T.act a.saved.left.claim
      (prod T (between t (a.haltAt s) a.output)) := by
  unfold PortRef.kind at left
  rw [F.debit_known S reg step h,incoming,ite_eq_left left];rfl

variable {F S reg step}

theorem Together.same_debit (k : F.Together a t t') (ready : West.Ready S s step) :
    F.debit S reg step t a.output=F.debit S reg step t' a.output := by
  simp only [F.debit_known S reg step k.known,F.debit_known S reg step k.again,incoming,
    k.same_v (reg:=reg) ready,same_interval k.past (k.known.halt F.space).2]

end Almanac

theorem CommonSite.debit (h : CommonSite F r w v q) (ready : West.Ready S s step)
    (u : a.Known L (erase w)) (early : a.output<q) :
    F.debit S reg step (erase w) a.output=F.debit S reg step (erase v) a.output := by
  have lo := Nat.le_of_lt early
  have x := Nat.le_trans (u.halt F.space).2 lo
  have k : F.Together a (erase w) (erase v) :=
    ⟨h.first,h.second,u,u.from_past h.same early,h.same.shorter lo,
      Nat.le_trans x (Nat.le_of_lt h.here.1),Nat.le_trans x (Nat.le_of_lt h.later)⟩
  exact k.same_debit ready

end
end GSH.Mixed.Cold
