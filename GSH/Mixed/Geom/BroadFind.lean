module

public import GSH.Mixed.Geom.BroadStart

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


theorem Origin.more (u : Geom.Tape A M Y g.d)
    (ok : WellFormed L t) (done : Through t) : Origin L (u++t) := by
  obtain ⟨z,j,k,y,id,_,hard⟩ := done
  have yes : Finished t (width z) k j y [] := ⟨z,id,rfl⟩
  obtain ⟨a⟩ := yes.display ok
  have : Closes L t a.pre a.frame :=
    ⟨a.eq.trans (List.append_nil _),a.valid,by rw [←a.kind];exact hard⟩
  exact .inr ⟨_,_,this.prepend u⟩

theorem Origin.seek {l t : Geom.Tape A M Y g.d} (old : WellFormed L l) (ok : WellFormed L t)
    (edge : Origin L l) (low : headAt l≤i) (high : i≤headAt (l++t)) :
    ∃ P Q, l++t=P++Q ∧ Origin L P ∧ WellFormed L P ∧ WellFormed L Q ∧
      headAt P≤i ∧ i≤headAt P+headAt (cutSeal Q).1 := by
  by_cases small : i≤headAt l+headAt (cutSeal t).1
  · exact ⟨l,t,rfl,edge,old,ok,low,small⟩
  have pos : 0<seals t := by
    apply Nat.lt_of_not_ge
    intro e
    rw [noSeal (Nat.eq_zero_of_le_zero e)] at small
    rw [head_advance] at high
    exact small high
  have new := Origin.more l ok.split.1 (through pos)
  have all : l++(cutSeal t).1++(cutSeal t).2=l++t := by rw [List.append_assoc,combined]
  obtain ⟨P,Q,id,other⟩ := Origin.seek (old.append ok.split.1) ok.split.2 new
    (show headAt (l++(cutSeal t).1)≤i by rw [head_advance];omega)
    (by rw [all];exact high)
  exact ⟨P,Q,all.symm.trans id,other⟩
termination_by seals t
decreasing_by exact (suffix_lt pos).1

theorem Origin.find (ok : WellFormed L t) (live : i≤headAt t) :
    ∃ P Q, t=P++Q ∧ Origin L P ∧ WellFormed L P ∧ WellFormed L Q ∧
      headAt P≤i ∧ i≤headAt P+headAt (cutSeal Q).1 :=
  Origin.seek .nil ok (.inl rfl) (Nat.zero_le _) live

theorem Base.find (ok : WellFormed L W) (live : i≤headAt W) :
    ∃ P Q, W=P++Q ∧ Origin L P ∧ Base L P Q i := by
  obtain ⟨P,Q,e,h,left,right,early,late⟩ := Origin.find ok live
  exact ⟨P,Q,e,h,Base.chapter left right h early late⟩

theorem Broad.find (h : Broad H W i j) :
    ∃ P Q, W=P++Q ∧ Origin L P ∧ Base L P Q i :=
  Base.find h.valid (Nat.le_trans h.order (Nat.le_trans (Nat.le_add_right ..) h.span))

end
end GSH.Relocation

