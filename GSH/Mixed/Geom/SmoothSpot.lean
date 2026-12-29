module

public import GSH.Mixed.Geom.SmoothEnd
public import GSH.Mixed.Vision

@[expose] public section

/-! Transfer of completed literal declarations to a unilateral
reading before a pending contact. -/
set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Geom.Tape Avoider GSH.Incidence GSH.Mixed.PacketSpec
open scoped Classical
noncomputable section
variable {α M V Aux Z : Type} {p : Param} {U : GSH.Beacon.Tables p} {s d L b : Nat}
  {D : GSH.Beacon.Ports U s} {a : α} {i j l : Nat}

theorem Spot.from_smooth {t u : Tape α M Z d} {k : Basis α M Z d}
    (h : Spot L t l i k) (past : Smooth a t u j) (lt : i<j) :
    Spot L u l i k := by
  obtain ⟨x,f,y,e,rfl,rfl,rfl⟩ := h
  have text : t=(x++f.interior) ++ .output f.endTrim f.kind f.payload :: y := by
    rw [e.text,Frame.emit,←List.append_assoc,List.append_assoc]
    rfl
  have early : headAt (x++f.interior)<j := by
    simpa only [endAt,headAt,letters_append,Frame.letters_interior,List.length_append] using lt
  obtain ⟨z,same⟩ := past.earlier text e.active early
  refine ⟨x,f,z,⟨?_,e.active,e.valid⟩,rfl,rfl,rfl⟩
  simp only [same,Frame.emit,Frame.closing,List.append_assoc,List.singleton_append]

namespace PortRef
variable {t u : Incidence.Program α M V D b Aux d} {m : PortRef α M V D b Aux d}

theorem Known.from_smooth (h : m.Known L t) (past : Smooth a t u j) (lt : m.output<j) :
    m.Known L u := Spot.from_smooth h past lt

theorem smooth_fixed (past : Smooth a t u j) (lt : i<j) (pos : 0<L) :
    lookup L t i=lookup L u i := by
  have hold {t u : Incidence.Program α M V D b Aux d} {m : PortRef α M V D b Aux d}
      (prf : Smooth a t u j) (h : lookup L t i=some m) : lookup L u i=some m := by
    obtain ⟨k,rfl⟩ := lookup_known h
    exact (k.from_smooth prf lt).lookup pos
  cases x : lookup L t i with
  | some m => exact (hold past x).symm
  | none =>
    cases y : lookup L u i with
    | none => rfl
    | some m => exact x.symm.trans (hold past.symm y)

end PortRef
end
end GSH.Mixed.Cold
