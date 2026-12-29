module

public import GSH.Mixed.Geom.ArrivalV

@[expose] public section

/-! The spelling through the V and the open approach both occur
on the prefix retained at the first new hard event. -/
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


namespace ArrivalV
variable (entry : ArrivalV H (P++Q) i a₀) (old : WellFormed L P)
    (tail : WellFormed L Q) (endAt : a₀.output≤headAt P)
include entry endAt

omit entry in
theorem shared : SamePast (P++Q) P a₀.output :=
  ⟨P,Q,[],rfl,(List.append_nil _).symm,endAt⟩

include old tail

theorem together (fin : H.Final) : H.Together a₀ (P++Q) P :=
  ⟨entry.valid,old,entry.known,short_port entry.known old tail H.length_pos endAt,
    shared (Q:=Q) endAt,below_halt fin entry.known,
    below_halt fin (short_port entry.known old tail H.length_pos endAt)⟩

theorem shortened (fin : H.Final) : ArrivalV H P i a₀ := by
  have late := entry.late
  have e : SamePast (P++Q) P i := (shared (Q:=Q) endAt).shorter (by omega)
  have seen := H.same_site entry.valid old e entry.alive.2
  refine ⟨old,⟨fin.available old e.lengths.2 seen,seen⟩,
    short_alone entry.mark old tail H.length_pos endAt,late,
    fun z yes h => entry.none z (extend_port yes Q) h,?_⟩
  rcases entry.calm with c|⟨u,v,small,far,k,pos,less,per⟩
  · exact .inl c
  refine .inr ⟨u,a₀.input-s.R,small,by omega,k,pos,less,?_⟩
  intro j left right
  change observed T R P _=observed T R P _
  have := H.space.facts
  have := H.space.long
  have := entry.known.long
  have h := shared (Q:=Q) endAt
  rw [←h.observed T R (by omega : j+k+10*g.d<a₀.output),←h.observed T R (by omega : j+10*g.d<a₀.output)]
  exact per j left (by omega)


end ArrivalV
end
end GSH.Relocation


