module

public import GSH.Service.Launch

@[expose] public section

/-!
Every active output strictly before a common letter gap is
already determined there, even with arbitrarily many null
operations. This is used independent of actual visit times.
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

variable {d i j l : Nat}

theorem Spot.from_past {t u : Tape A M Y d} {a : Basis A M Y d}
    (h : Spot L t l i a) (past : SamePast t u j) (lt : i<j) :
    Spot L u l i a := by
  obtain ⟨x,y,z,rfl,rfl,hx⟩ := past
  change j≤headAt x at hx
  obtain ⟨p,f,q,e,rfl,rfl,rfl⟩ := h
  rcases List.append_eq_append_iff.mp e.text with ⟨r,eq,_⟩|⟨r,eq,_⟩
  · have w : headAt f.emit=f.writing.length := by simp [headAt]
    have b := congrArg headAt eq
    rw [head_advance,head_advance,w] at b
    unfold endAt at lt
    omega
  · exact ⟨_,f,r++z,⟨by rw [eq,List.append_assoc],e.active,e.valid⟩,rfl,rfl,rfl⟩

theorem PortRef.Known.from_past {t u : Incidence.Program A M V D b Aux d}
    {m : PortRef A M V D b Aux d} (h : m.Known L t) (past : SamePast t u j)
    (lt : m.output<j) :
    m.Known L u := Spot.from_past h past lt

theorem PortRef.fixed {t u : Incidence.Program A M V D b Aux d}
    (past : SamePast t u j) (lt : i<j) (pos : 0<L) :
    lookup L t i=lookup L u i := by
  have hold {t u : Incidence.Program A M V D b Aux d} {m : PortRef A M V D b Aux d}
      (p : SamePast t u j) (h : lookup L t i=some m) : lookup L u i=some m := by
    obtain ⟨a,rfl⟩ := lookup_known h
    exact (a.from_past p lt).lookup pos
  cases x : lookup L t i with
  | some m => exact (hold past x).symm
  | none =>
    cases y : lookup L u i with
    | none => rfl
    | some m =>
      have r : SamePast u t j := by
        obtain ⟨a,c,d,rfl,rfl,l⟩ := past
        exact ⟨a,d,c,rfl,rfl,l⟩
      exact x.symm.trans (hold r y)

end
end GSH.Mixed.Cold
