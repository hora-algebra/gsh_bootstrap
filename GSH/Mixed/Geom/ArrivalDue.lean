module

public import GSH.Mixed.Geom.ArrivalCut

@[expose] public section

/-! A high sender reaches the same V on the retained episode. The
proof transports both the nominal charge and the literal interval. -/
set_option autoImplicit false
namespace GSH.Relocation
open GSH.Avoider GSH.Recall GSH.Mixed GSH.Mixed.Geom Geom.Tape GSH.Mixed.Cold
open scoped Classical
noncomputable section

variable {A M V Y : Type} {L : Nat} {g : RawScale} {T : Action A M V}
    {R : Raw A g} {s : GSH.Sites.Scale} {C : Code A M}
    {t u v w l r l' r' : Geom.Tape A M Y g.d} {a b i j k n m p₀ q z : Nat}
    {F : Almanac T R s C L Y} {f : Frame A M Y g.d}
    {i' j' k' q' n' m' fore aft : Nat}


open Incidence GSH.Mixed.PacketSpec
variable {p : Param} {U : GSH.Beacon.Tables p} {d b₀ : Nat} {Aux : Type}
  {D : GSH.Beacon.Ports U d}
  {H : Almanac T R s C L (Record D M V b₀ Aux)}
  {P Q Z W X : Incidence.Program A M V D b₀ Aux g.d}
  {a₀ c₀ : PortRef A M V D b₀ Aux g.d}

variable {E I : Type} {K : Dispatch.Service T p}
    {P₀ : Pinning.Config E K.n K.τ}
    {S : Dispatch.Station K P₀} {num step : Int}
    {reg : Pilot.Registry I num S.F.N}
    {w₀ : Journal A M (Record D M V b₀ Aux) g.d}
    {f₀ : Frame A M (Record D M V b₀ Aux) g.d}
    {t₀ u₀ v₀ : Incidence.Program A M V D b₀ Aux g.d}


structure ReceiptV (H : Almanac T R s C L (Record D M V b₀ Aux))
    (S : Dispatch.Station K P₀) (reg : Pilot.Registry I num S.F.N) (step : Int)
    (P Q : Incidence.Program A M V D b₀ Aux g.d)
    (i i' n m : Nat) (a c : PortRef A M V D b₀ Aux g.d) : Prop where
  entry : ArrivalV H Q i' c
  shift : a.Shift c n m
  data : H.vData S reg step P a.output=H.vData S reg step Q c.output
  debit : H.debit S reg step P a.output=H.debit S reg step Q c.output
  text : between P i (a.haltAt s)=between Q i' (c.haltAt s)


namespace ArrivalV
variable (entry : ArrivalV H (P++Q) i a₀) (base : Base L P Q i)
include entry base


theorem translated (reg : Pilot.Registry I num S.F.N) (ready : Geom.West.Ready S s step)
    (fin : H.Final)
    (later : Late H (P++(cutSeal Q).1) (Z++(cutSeal Q).1) (headAt P) (headAt Z))
    (margin : (H.line (P++Q)).clock s.δ (headAt P)+400*s.δ≤
      (H.line (P++Q)).clock s.δ i)
    (pos : i+headAt Z=i'+headAt P) :
    ∃ c, ReceiptV H S reg step (P++Q) (Z++(cutSeal Q).1) i i' (headAt P) (headAt Z) a₀ c := by
  obtain ⟨e,k⟩ := entry.trim base fin
  have far : headAt P+400*s.δ≤i := by
    have := base.early
    have := (H.line (P++Q)).at_most s.δ base.early
    omega
  have late := Nat.le_of_lt entry.late
  have cost := Nat.le_trans (entry.charge base fin (fore:=400) margin)
    ((H.line (P++(cutSeal Q).1)).ordered s.δ late)
  obtain ⟨c,f,shift⟩ := e.transfer later far pos
  refine ⟨c,f,shift,(k.same_v ready).trans (later.vData ready e.known f.known shift cost),
    (k.same_debit ready).trans (later.debit ready e.known f.known shift cost),?_⟩
  have after := Nat.lt_of_not_ge
    (fun ge => Almanac.deep_empty entry.valid entry.known ge late entry.alive.2)
  have := H.space.facts
  have := H.space.large
  rw [Almanac.same_interval (k.past.shorter (entry.known.halt H.space).2) (Nat.le_of_lt after)]
  exact later.segment pos (shift.halt H.space) (by omega) (by omega)


end ArrivalV
end
end GSH.Relocation


