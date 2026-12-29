module

public import GSH.Mixed.Geom.RoleNominal

@[expose] public section

/-! Every actual signed debit, including a nominal single-V
reading ending at a hard closure, translates across the two
histories after 400 units of the common suffix. -/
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


theorem vData (ready : West.Ready S s step)
    (old : a.Known L t) (new : a'.Known L u) (e : a.Shift a' x y)
    (far : (F.line t).clock s.δ x+400*s.δ≤(F.line t).clock s.δ a.output) :
    F.vData S reg step t a.output=F.vData S reg step u a'.output := by
  have high := old.span h.old F
  have move := h.discrepancy e.input (by have := h.paid old far;omega)
  apply option_eq
  intro v
  exact ⟨h.v_send ready old new (by omega) e,h.symm.v_send ready new old (by omega) e.symm⟩

theorem debit (ready : West.Ready S s step)
    (old : a.Known L t) (new : a'.Known L u) (e : a.Shift a' x y)
    (far : (F.line t).clock s.δ x+400*s.δ≤(F.line t).clock s.δ a.output) :
    F.debit S reg step t a.output=F.debit S reg step u a'.output := by
  have rate := h.vData (reg:=reg) ready old new e far
  have remain := h.paid old far
  have := F.space.facts
  have := old.halt F.space
  rw [F.debit_known S reg step old,F.debit_known S reg step new,
    h.segment (e.halt F.space) e.output (by omega) (by omega),
    Almanac.incoming,Almanac.incoming,rate,e.data]

theorem debit_end (ready : West.Ready S s step)
    (old : a.Known L t) (new : a'.Known L u) (eq : a.output+y=a'.output+x)
    (far : (F.line t).clock s.δ x+400*s.δ≤(F.line t).clock s.δ a.output) :
    F.debit S reg step t a.output=F.debit S reg step u a'.output :=
  h.debit ready old new (h.identify old
    (by have := h.paid old far;have := F.space.facts;have := old.long;omega) new eq) far

end Late
end
end GSH.Mixed.Cold
