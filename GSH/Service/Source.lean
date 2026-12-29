module

public import GSH.Service.Both
public import GSH.Mixed.Geom.WestActual

@[expose] public section

/-!
The incoming observer on a single V. The short method uses
the two-gap arithmetic test including the no-site condition.
The long method uses only the signed origin from the low data.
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
variable {F S} {reg step} {u : Gap b}

theorem prior_halt (wf : Tape.WellFormed L t) (yes : m.Known L t)
    (old : (F.line t).site i) (early : i≤m.output) : i<m.haltAt s :=
  Nat.lt_of_not_ge (fun late => deep_empty wf yes late early old)

theorem v_short (ready : West.Ready S s step)
    (wf : Tape.WellFormed L t) (yes : m.Known L t)
    (brief : West.Names S reg step s (F.line t) c i l)
    (stored : m.saved.x=some u) (small : u.exact ∧ u.span.val≤L)
    (atCut : (c:Int)=m.left+u.span.val) :
    F.vData S reg step t m.output=
      some (T.act (S.read l).1.claim (prod T (between t i (m.haltAt s)))) := by
  have e : c≤m.output := by
    have := yes.long
    unfold PortRef.left at atCut
    omega
  have le := prior_halt (F:=F) wf yes brief.1 (Nat.le_trans brief.2.2.1 e)
  rw [F.v_known S reg step yes,vAt,stored]
  simp only [ite_eq_left small]
  exact F.short_true S reg step ready wf brief
    (by have := m.halt_eq F.space;omega) (Nat.le_of_lt le) (Nat.le_trans e yes.long.2.1)

theorem v_long {x : Origin b V} (reg : Pilot.Registry I num S.F.N) (step : Int)
    (wf : Tape.WellFormed L t) (yes : m.Known L t)
    (old : (F.line t).site i) (early : i≤m.output)
    (stored : m.saved.x=some u) (large : u.exact=false)
    (record : m.saved.source=some x) (atCut : (i:Int)=m.left+x.offset) (near : -(s.δ:Int)≤x.offset) :
    F.vData S reg step t m.output=
      some (T.act x.claim (prod T (between t i (m.haltAt s)))) := by
  have e := prior_halt (F:=F) wf yes old early
  rw [F.v_known S reg step yes,vAt,stored]
  simp only [large,Bool.false_eq_true,false_and,ite_false,record,Option.bind_some,ite_eq_left near]
  exact transfer_true _ (Nat.le_of_lt e) (by have := m.halt_eq F.space;omega)

end Almanac
end
end GSH.Mixed.Cold
