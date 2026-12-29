module

public import GSH.Mixed.Geom.RoleBrief

@[expose] public section

/-! The signed long source is validated at its lower bound.
Thus every successful short or long reading at a late role
uses only literal products strictly following the boundary. -/
set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Geom.Tape Avoider GSH.Recall GSH.Incidence GSH.Mixed.PacketSpec
open scoped Classical
noncomputable section

variable {α M V Aux : Type} {p : Param} {U : GSH.Beacon.Tables p} {n b L : Nat}
  {D : GSH.Beacon.Ports U n} {g : RawScale} {T : Action α M V}
  {R : Raw α g} {s : GSH.Sites.Scale} {C : Code α M}
  {F : Almanac T R s C L (Record D M V b Aux)}
  {a a' c c' z z' : PortRef α M V D b Aux g.d}
  {t u v w l r : Incidence.Program α M V D b Aux g.d}
  {x y i j k q h₀ d i' j' : Nat}

open GSH.Dispatch
variable {E : Type} {K : Dispatch.Service T p}
    {P : Pinning.Config E K.n K.τ}
    {S : Station K P} {I : Type} {num step : Int}
    {reg : Pilot.Registry I num S.F.N}

namespace Late
variable (h : Late F t u x y)
include h


theorem long {v : V} {m : Origin b V}
    (far : (F.line t).clock s.δ x+200*s.δ≤(F.line t).clock s.δ a.input)
    (e : a.Shift a' x y) (near : -(s.δ:Int)≤m.offset)
    (yes : Almanac.transfer (T:=T) (m.offset-100*s.δ) m.claim t (a.haltAt s)=some v) :
    Almanac.transfer (T:=T) (m.offset-100*s.δ) m.claim u (a'.haltAt s)=some v := by
  obtain ⟨i,_,le,w₀,val⟩ := Earlier.used yes
  have after : x<i := by
    apply Nat.lt_of_not_ge
    intro low
    have z := a.halt_eq F.space
    unfold PortRef.left at z
    have := F.space.facts
    have := F.space.large
    have earlier : a.input≤x+2*s.δ := by omega
    have := (F.line t).ordered s.δ earlier
    have := (F.line t).at_most s.δ (Nat.le_add_right x (2*s.δ))
    omega
  let i' := y+(i-x)
  have eq : i+y=i'+x := by unfold i';omega
  have adj := e.halt F.space
  rw [Almanac.transfer_true (i:=i') _ (by omega) (by omega),
    ←h.segment eq adj after (by omega)]
  exact congrArg some val

theorem v_send {v : V} (ready : West.Ready S s step)
    (old : a.Known L t) (new : a'.Known L u)
    (far : (F.line t).clock s.δ x+200*s.δ≤(F.line t).clock s.δ a.input)
    (e : a.Shift a' x y) (yes : F.vData S reg step t a.output=some v) :
    F.vData S reg step u a'.output=some v := by
  rw [F.v_known S reg step old,Almanac.vAt] at yes
  rw [F.v_known S reg step new,←e.saved,Almanac.vAt]
  cases hx : a.saved.x with
  | none => simp [hx] at yes
  | some b =>
    rw [hx] at yes
    dsimp only at yes ⊢
    split at yes
    next small =>
      rw [ite_eq_left small]
      exact h.short ready far e yes
    next large =>
      rw [ite_eq_right large]
      cases hv : a.saved.source <;> simp only [hv,Option.bind_none,Option.bind_some] at yes ⊢
      · contradiction
      split at yes
      next near => rw [ite_eq_left near];exact h.long far e near yes
      contradiction

end Late
end
end GSH.Mixed.Cold
