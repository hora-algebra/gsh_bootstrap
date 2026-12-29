module

public import GSH.PortStop.Reserve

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
namespace Dossier
variable {S S₁ : RegisterState A M V D b Aux g.d}

variable {v₀ v₁ v₂ : V}
  {X : RegisterState A M V D b Aux g.d}
  {m₀ : Mandate p M V}
  {base : Journal A M (Record D M V b Aux) g.d}


theorem hard_shape (positive : 0<L) (u : a.Known L t) (one : One t) (hard : a.kind.hard) :
    a.output=headAt t ∧ index t a.output+1=t.length ∧ seals t ≠ 0 := by
  obtain ⟨x,f,y,m,_,endAt,data⟩ := u
  have z : f.kind.hard := by rw [PortRef.kind,←data] at hard;exact hard
  have eq : y=[] := by
    apply Classical.byContradiction
    intro no
    apply one
    exact ⟨_,_,m.1,by rw [seals_append,Frame.seals_emit,ite_eq_left z];omega,no⟩
  have text : t=x++f.emit := by rw [m.1,eq,List.append_nil]
  have clear : headAt t=a.output := by
    rw [text,head_advance,←endAt]
    simp [headAt,Tape.endAt]
  refine ⟨clear.symm,?_,by rw [text,seals_append,Frame.seals_emit,ite_eq_left z];omega⟩
  have active := m.3.pure m.2
  have nonempty : f.writing≠[] := by
    have := active.1
    intro h;rw [h,List.length_nil] at this;omega
  let u := f.writing.dropLast
  let a₀ := f.writing.getLast nonempty
  have literal : f.writing=u++[a₀] := (List.dropLast_concat_getLast nonempty).symm
  let w : Incidence.Program A M V D b Aux g.d :=
    (x++[f.opening])++Tape.plain u
  have form : t=(w++[.letter a₀])++[f.closing] := by
    rw [text,active.2,literal,Tape.plain_append]
    simp only [w,List.append_assoc];rfl
  have head : a.output=headAt (w++[.letter a₀]) := by
    rw [←clear,form,head_advance]
    rfl
  rw [form,head,(show Canonical (w++[.letter a₀]) from .inr ⟨w,a₀,rfl⟩).index_eq,
    List.length_append,List.length_singleton]
  simp


end Dossier
end
end GSH.Mixed.Cold

