module

public import GSH.Mixed.Geom.PersistentView

@[expose] public section

/-! A common site seen through a literal prefix survives cropping
at the first seal, unless that entire segment already agrees. -/
set_option autoImplicit false
namespace GSH.Joining
open Mixed Mixed.Cold
open GSH.Avoider GSH.Recall GSH.Mixed.Geom Geom.Tape
open scoped Classical
noncomputable section

variable {α M V D : Type} {L : Nat} {g : RawScale} {T : Action α M V}
  {R : Raw α g} {s : GSH.Sites.Scale} {C : Code α M}
  {t u v w l r l' r' : Geom.Tape α M D g.d} {a b i j k n m p q z : Nat}
  {F : Almanac T R s C L D} {f : Frame α M D g.d}

variable {x y i' j' z' : Nat}


theorem before_seal (past : SamePast t u q) :
    ((cutSeal t).1=(cutSeal u).1 ∧ Through (cutSeal t).1) ∨
    SamePast (cutSeal t).1 (cutSeal u).1 q := by
  obtain ⟨p,z,z',rfl,rfl,le⟩ := past
  rcases through_or_clear p with hard|empty
  · left
    have e (w : Geom.Tape α M D g.d) : (cutSeal (p++w)).1=(cutSeal p).1 := by
      conv => lhs;rw [←combined p,List.append_assoc,hard.split]
    rw [e,e]
    exact ⟨rfl,hard⟩
  rw [clear empty,clear empty]
  exact .inr ⟨p,_,_,rfl,rfl,le⟩

theorem first_past (le : q≤headAt (cutSeal t).1) : SamePast t (cutSeal t).1 q :=
  ⟨(cutSeal t).1,(cutSeal t).2,[],(combined t).symm,(List.append_nil _).symm,le⟩

theorem inward_first (fin : F.Final) (a : WellFormed L t) (b : WellFormed L u)
    (h : Inward F t u x n) :
    ((cutSeal t).1=(cutSeal u).1 ∧ Through (cutSeal t).1) ∨
    Inward F (cutSeal t).1 (cutSeal u).1 x n := by
  obtain ⟨q,past,lo,live,_,hit,other,price⟩ := h
  rcases before_seal past with hard|short
  · exact .inl hard
  have p := a.split.1
  have z := b.split.1
  have pt := first_past (t:=t) short.lengths.1
  have pu := first_past (t:=u) short.lengths.2
  have old := F.same_site a p pt hit
  have new := F.same_site b z pu other
  have eq := concurrent fin a p pt live hit
  rw [eq x (Nat.le_of_lt lo),eq q (Nat.le_refl _)] at price
  exact .inr ⟨q,short,lo,fin.available p short.lengths.1 old,
    fin.available z short.lengths.2 new,old,new,price⟩

end
end GSH.Joining
