module

public import GSH.Mixed.Geom.BroadFind

@[expose] public section

/-! Attach the external assignment to a chosen retained tape base.
The marker is allowed to be anywhere in the retained suffix. -/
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


open GSH.Joining
variable {E : Type}
    {w₀ : Wire A M (Record D M V b₀ Aux) E g.d}

theorem Base.wire (base : Base L P Q i) (text : Wire.bare w₀=P++Q)
    (hist : History L Z) :
    ∃ u₀ v₀ : Wire A M (Record D M V b₀ Aux) E g.d,
      w₀=u₀++v₀ ∧ Wire.bare u₀=P ∧ Wire.bare v₀=Q ∧
      openedTape Z v₀=Z++(cutSeal Q).1 ∧
      ∀ k k', headAt P≤k → k+headAt Z=k'+headAt P → Earlier L w₀ v₀ Z k k' := by
  obtain ⟨u₀,v₀,id,old,new⟩ := List.map_eq_append_iff.mp text
  change Wire.bare u₀=P at old
  change Wire.bare v₀=Q at new
  refine ⟨u₀,v₀,id,old,new,?_,?_⟩
  · rw [←new]
    unfold openedTape
    rw [Wire.cut]
  intro k k' pos eq
  have len : headAt u₀=headAt P := by rw [←old];simp [headAt]
  refine ⟨⟨u₀,id,?_,by omega,by omega⟩,hist,?_⟩
  · apply Labels.plain_syntax (h:=Prod.fst)
    change WellFormed L (Wire.bare u₀)
    rw [old]
    exact base.left
  apply Labels.plain_syntax (h:=Prod.fst)
  change WellFormed L (Wire.bare v₀)
  rw [new]
  exact base.right

theorem Base.revise (base : Base L P Q i) (hist : History L Z)
    (late : i≤j) (pos : j+headAt Z=j'+headAt P) :
    Revises L (P++Q) (Z++(cutSeal Q).1) j j' :=
  ⟨P,Z,Q,rfl,rfl,base.left,hist,base.right,Nat.le_trans base.early late,pos⟩

end
end GSH.Relocation

