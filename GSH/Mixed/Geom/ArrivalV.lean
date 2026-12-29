module

public import GSH.Mixed.Geom.ArrivalEnd

@[expose] public section

/-! The arrival at a lone physical V is captured by its actual record
and the divided interval before the corresponding halt. -/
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


theorem discover (valid : WellFormed L P) (h : Active P i) :
    ∃ a : PortRef A M V D b₀ Aux g.d, a.Known L P ∧ a.output=i := by
  obtain ⟨_,_,_,_,out,active⟩ := h
  obtain ⟨q⟩ := out.display valid
  refine ⟨Fixture.Cove.name q.pre q.frame,Fixture.Cove.known
    (by rw [←q.kind];exact active) q.valid q.eq,?_⟩
  change headAt q.pre+q.frame.writing.length=i
  have := q.place
  unfold width headAt at *
  omega

structure ArrivalV (H : Almanac T R s C L (Record D M V b₀ Aux))
    (P : Incidence.Program A M V D b₀ Aux g.d)
    (i : Nat) (a : PortRef A M V D b₀ Aux g.d) : Prop where
  valid : WellFormed L P
  alive : Alive (H.line P) i
  mark : a.Alone L P
  late : i<a.output
  none : ∀ z : PortRef A M V D b₀ Aux g.d, z.Known L P → z.output<a.output → z.output<i
  calm : Approach (H.actual P valid) i a.input

namespace ArrivalV

theorem of_ramp (valid : WellFormed L P)
    (r : Ramp (H.actual P valid) i u₀ f₀ v₀)
    (alone : a₀.Alone L P) (start : a₀.input=headAt u₀) (stop : a₀.output=endAt u₀ f₀) :
    ArrivalV H P i a₀ := by
  have late : i<endAt u₀ f₀ := Nat.lt_trans r.boundary.2.1 r.arrives.slot_before.2.1
  refine ⟨valid,⟨r.live,r.site⟩,alone,by omega,?_,by rw [start];exact r.calm⟩
  intro z know prior
  obtain ⟨a,b,c,e,_,out,_⟩ := Spot.installed (A:=H.actual P valid) know
  have early := r.earlier _ (e.output.active e.active) (by omega)
  have := e.geometry
  have := H.space.facts
  exact Nat.lt_of_not_ge fun bad => e.void (by omega) (by omega) r.site

variable (arrival : ArrivalV H P i a₀)
include arrival

theorem known : a₀.Known L P := arrival.mark.1.1

theorem ramp :
    ∃ u f v, Ramp (H.actual P arrival.valid) i u f v ∧ a₀.output=endAt u f := by
  obtain ⟨u,f,v,step,st,en,_⟩ := Spot.installed (A:=H.actual P arrival.valid) arrival.known
  refine ⟨u,f,v,⟨step,arrival.alive.2,arrival.alive.1,?_,?_,?_⟩,en.symm⟩
  · have := arrival.late
    omega
  · intro j active early
    obtain ⟨z,yes,out⟩ := discover arrival.valid active
    have := arrival.none z yes (by omega)
    omega
  rw [st]
  exact arrival.calm

theorem before (text : P=Journal.erase w₀) (here : Attend (H.changed w₀) i)
    (pending : Pending w₀ i) : BeforeV H w₀ i a₀.output := by
  obtain ⟨u,f,v,h,e⟩ := arrival.ramp
  rw [e]
  exact before_v h text here pending

theorem soft : SoftZone L P i a₀.output :=
  fun z yes lo hi => False.elim (Nat.not_lt_of_ge (Nat.le_of_lt lo) (arrival.none z yes hi))

end ArrivalV
end
end GSH.Relocation

