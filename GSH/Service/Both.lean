module

public import GSH.Service.Shared

@[expose] public section

/-! Computing the single V term needs no continuation of a
completed low output. This includes a closing hard step. -/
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
variable {F} {S} {reg step}
namespace Together
variable (k : F.Together m t t')
include k

theorem send_brief (ready : West.Ready S s step) {u : Gap b} (fit : u.span.val≤L)
    (ex : F.shortAt S reg step (u.span.val-100*(s.δ:Int)) t (m.haltAt s)=some o) :
    F.shortAt S reg step (u.span.val-100*(s.δ:Int)) t' (m.haltAt s)=some o := by
  obtain ⟨a,l,h,⟨c,w,_,_,name⟩,e⟩ := Earlier.used ex
  have stop : c≤m.output := by
    have := k.known.long
    have := m.halt_eq F.space
    unfold PortRef.left at this
    omega
  have z := k.same_west S reg step stop name
  rw [F.short_true S reg step ready k.two z.2 w h (Nat.le_trans stop k.again.long.2.1),
    ←k.same_rate h]
  exact congrArg some e

theorem send_long {z : Int} {x : V}
    (ex : transfer (T:=T) z x t (m.haltAt s)=some o) :
    transfer (T:=T) z x t' (m.haltAt s)=some o := by
  obtain ⟨a,_,h,w,e⟩ := Earlier.used ex
  rw [transfer_true x h w,←k.same_rate h]
  exact congrArg some e

theorem send (ready : West.Ready S s step) (ex : F.vData S reg step t m.output=some o) :
    F.vData S reg step t' m.output=some o := by
  rw [F.v_known S reg step k.known,vAt] at ex
  rw [F.v_known S reg step k.again,vAt]
  cases hx : m.saved.x with
  | none => simp [hx] at ex
  | some a =>
    rw [hx] at ex
    dsimp only at ex ⊢
    split at ex
    next yes =>
      rw [ite_eq_left yes]
      exact k.send_brief ready yes.2 ex
    next no =>
      rw [ite_eq_right no]
      cases hv : m.saved.source <;> simp only [hv,Option.bind_none,Option.bind_some] at ex ⊢
      · contradiction
      split at ex
      next close => rw [ite_eq_left close];exact k.send_long ex
      contradiction

theorem same_v (ready : West.Ready S s step) :
    F.vData S reg step t m.output=F.vData S reg step t' m.output := by
  cases e : F.vData S reg step t m.output with
  | some o => exact (k.send ready e).symm
  | none =>
    cases h : F.vData S reg step t' m.output with
    | none => rfl
    | some o => exact e.symm.trans (k.symm.send ready h)

end Together
end Almanac
end
end GSH.Mixed.Cold
