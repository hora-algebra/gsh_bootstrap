module

public import GSH.Mixed.Geom.ArrivalShift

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
variable (entry : ArrivalV H (P++Q) i a₀) (base : Base L P Q i)
include entry base


theorem limit : a₀.output≤headAt P+headAt (cutSeal Q).1 := by
  have soft : SoftZone L (P++Q) (headAt P) a₀.output :=
    fun z yes lo hi => base.clear yes lo (entry.none z yes hi)
  exact soft.cut base.right H.length_pos entry.known.long.2.1

theorem trim (fin : H.Final) :
    ArrivalV H (P++(cutSeal Q).1) i a₀ ∧ H.Together a₀ (P++Q) (P++(cutSeal Q).1) := by
  have low := entry.limit base
  have old := base.left.append base.right.split.1
  have new := base.right.split.2
  have endAt : a₀.output≤headAt (P++(cutSeal Q).1) := by rw [head_advance];exact low
  have e : P++(cutSeal Q).1++(cutSeal Q).2=P++Q := by rw [List.append_assoc,combined]
  rw [←e] at entry
  rw [←e]
  exact ⟨entry.shortened old new endAt fin,entry.together old new endAt fin⟩

theorem nonempty : (cutSeal Q).1≠[] := by
  have h := entry.limit base
  have := base.early
  have := entry.late
  intro eq
  rw [eq,show headAt ([] : Incidence.Program A M V D b₀ Aux g.d)=0 from rfl] at h
  omega

theorem charge (fin : H.Final)
    (cost : (H.line (P++Q)).clock s.δ (headAt P)+fore*s.δ≤(H.line (P++Q)).clock s.δ i) :
    (H.line (P++(cutSeal Q).1)).clock s.δ (headAt P)+fore*s.δ≤
      (H.line (P++(cutSeal Q).1)).clock s.δ i := by
  obtain ⟨e,k⟩ := entry.trim base fin
  have past := k.past.shorter (Nat.le_of_lt entry.late)
  have same := fin.shared entry.valid e.valid past entry.alive
  rw [←same.clock entry.alive.2 base.early,←same.clock entry.alive.2 (Nat.le_refl _)]
  exact cost


end ArrivalV
end
end GSH.Relocation


