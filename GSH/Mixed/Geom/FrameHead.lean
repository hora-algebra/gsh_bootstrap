module

public import GSH.Mixed.Geom.ArrivalVReady
public import GSH.PortFront.Receive

@[expose] public section

/-! A short V-episode includes the whole physical V-frame, with no
earlier seal in the part remaining after the chosen restart. -/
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


open GSH.Fixture

theorem ShortV.frame (h : ShortV H P Q W i a₀)
    (active : ActiveFrame L W t₀ f₀ u₀) (eq : a₀=Cove.name t₀ f₀) :
    ∃ x, History L x ∧ t₀=P++x ∧ Q=x++f₀.emit++u₀ := by
  obtain ⟨rfl,base,e,_⟩ := h
  subst a₀
  have low : headAt P < endAt t₀ f₀ := Nat.lt_of_le_of_lt base.early e.late
  have finish := finish_here active.text
  rcases finish.split with ⟨_,seen,_⟩|seen
  · have := seen.bounds
    unfold headAt width at *
    omega
  obtain ⟨d⟩ := seen.display base.right
  have moved : ActiveFrame L (P++Q) (P++d.pre) d.frame u₀ :=
    ⟨by simpa only [List.append_assoc] using congrArg (fun w => P++w) d.eq,
      by rw [←d.kind];exact active.active,d.valid⟩
  have same : endAt (P++d.pre) d.frame=endAt t₀ f₀ := by
    have := d.place
    rw [endAt,head_advance]
    unfold endAt headAt width at *
    omega
  have identified : t₀=P++d.pre ∧ f₀=d.frame := by
    have len := active.length
    have more := moved.length
    have := H.length_pos
    rcases active.order moved with k|⟨r,g,_⟩|k
    · omega
    · exact ⟨r,g⟩
    · omega
  have tail : Q=d.pre++f₀.emit++u₀ := d.eq.trans (congrArg (fun f : Frame A M (Record D M V b₀ Aux) g.d => d.pre++f.emit++u₀) identified.2.symm)
  refine ⟨d.pre,⟨d.prefix_ok,?_⟩,identified.1,tail⟩
  have hi : endAt t₀ f₀≤headAt P+headAt (cutSeal Q).1 := e.limit base
  have len := active.length
  have hp : headAt t₀=headAt P+headAt d.pre := (congrArg headAt identified.1).trans (head_advance ..)
  have := H.length_pos
  apply Joining.blank_before (w:=f₀.emit++u₀)
  rw [←List.append_assoc,←tail]
  omega

end
end GSH.Relocation

