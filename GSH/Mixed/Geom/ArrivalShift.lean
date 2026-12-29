module

public import GSH.Mixed.Geom.ArrivalCue

@[expose] public section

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
variable (entry : ArrivalV H P i a₀)
include entry


theorem moved (later : Late H P Q n m) (far : n+400*s.δ≤i)
    (pos : i+m=i'+n) (yes : c₀.Known L Q) (e : a₀.Shift c₀ n m) :
    ArrivalV H Q i' c₀ := by
  have alive : Alive (H.line Q) i' :=
    ⟨(later.live pos).mp entry.alive.1,by rw [←later.site pos (by omega)];exact entry.alive.2⟩
  have late := entry.late
  have slot := e.output
  have d := e.input
  have := H.space.facts
  have := H.space.large
  have := later.paid_site entry.known entry.alive.2 (Nat.le_of_lt late) far
  refine ⟨later.new,alive,later.alone entry.mark (by omega) yes e,by omega,?_,?_⟩
  · intro z known before
    apply Nat.lt_of_not_ge
    intro bad
    obtain ⟨z',k,s⟩ := later.symm.known known (by omega)
    have := s.output
    have := entry.none z' k (by omega)
    omega
  rcases entry.calm with h|⟨u,v,low,high,k,pk,lk,per⟩
  · exact .inl (by omega)
  refine .inr ⟨i'+200*s.R,c₀.input-s.R,by omega,by omega,k,pk,lk,?_⟩
  intro x start stop
  let y := x-m+n
  have eq : y+m=x+n := by unfold y;omega
  have eq' : y+k+m=x+k+n := by omega
  change observed T R Q _=observed T R Q _
  rw [←later.past eq' (by omega),←later.past eq (by omega)]
  exact per _ (by omega) (by omega)

theorem transfer (later : Late H P Q n m) (far : n+400*s.δ≤i) (pos : i+m=i'+n) :
    ∃ a', ArrivalV H Q i' a' ∧ a₀.Shift a' n m := by
  obtain ⟨a',k,e⟩ := later.known entry.known (by have := entry.late;omega)
  exact ⟨a',entry.moved later far pos k e,e⟩


end ArrivalV
end
end GSH.Relocation


