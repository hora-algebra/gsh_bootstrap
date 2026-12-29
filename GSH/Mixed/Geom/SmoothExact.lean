module

public import GSH.Mixed.Geom.SmoothSpot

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


theorem Spot.past_of_smooth {t u : Tape α M Z d} {k : Basis α M Z d}
    (h : Spot L t l i k) (past : Smooth a t u j) (lt : i<j) :
    SamePast t u i := by
  obtain ⟨x,f,y,e,rfl,rfl,rfl⟩ := h
  have text : t=(x++f.interior) ++ .output f.endTrim f.kind f.payload :: y := by
    rw [e.text,Frame.emit,←List.append_assoc,List.append_assoc]
    rfl
  have early : headAt (x++f.interior)<j := by
    simpa only [endAt,headAt,letters_append,Frame.letters_interior,List.length_append] using lt
  obtain ⟨z,same⟩ := past.earlier text e.active early
  exact ⟨_,_,_,text,same,by simp [endAt,headAt]⟩

theorem PortRef.Known.past_of_smooth {t u : Incidence.Program α M V D b Aux d}
    {m : PortRef α M V D b Aux d} (h : m.Known L t) (past : Smooth a t u j)
    (lt : m.output<j) : SamePast t u m.output := Spot.past_of_smooth h past lt

end
end GSH.Mixed.Cold
