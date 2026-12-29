module

public import GSH.Mixed.Geom.Mutual

@[expose] public section

/-! An episode view at a surviving coordinate. Its initial
history may be replaced arbitrarily before the surviving
coordinate. The last visible frame is the first hard. -/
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

variable {t' u' : Geom.Tape α M D g.d}

def Revises (L : Nat) (t t' : Geom.Tape α M D g.d) (x y : Nat) :=
  ∃ l r v, t=l++v ∧ t'=r++(cutSeal v).1 ∧ WellFormed L l ∧ History L r ∧
    WellFormed L v ∧ headAt l≤x ∧ x+headAt r=y+headAt l

namespace Revises

theorem of_cut (h : WellFormed L l) (a : History L r) (b : WellFormed L t)
    (first : headAt l≤x) (e : x+headAt r=y+headAt l) :
    Revises L (l++t) (cutSeal (r++t)).1 x y :=
  ⟨l,r,t,rfl,by rw [clear a.2],h,a,b,first,e⟩

theorem front (h : WellFormed L t) (x : Nat) : Revises L t (cutSeal t).1 x x :=
  ⟨[],[],t,rfl,rfl,.nil,.nil L,h,Nat.zero_le _,rfl⟩

theorem single (h : Segment L t) (x : Nat) : Revises L t t x x := by
  simpa only [alone.mp h.2] using front h.1 x

variable (h : Revises L t u x y)
include h

theorem segment : Segment L u := by
  obtain ⟨_,_,_,_,rfl,_,a,b,_⟩ := h
  exact a.extend (front_segment b)

theorem short (fin : F.Final) (price : Short F t x k n) :
    Short F u y k (n+2) := by
  obtain ⟨l,r,v,rfl,rfl,z,p,a,first,e⟩ := h
  exact (Carries.of_episode fin (z.append a) p.1 a).short e first price

end Revises

theorem blank_before (h : headAt l<headAt (cutSeal (l++w)).1) : seals l=0 := by
  apply Nat.eq_zero_of_not_pos
  intro pos
  have e := (through pos).split ((cutSeal l).2 ++ w)
  rw [←List.append_assoc,combined] at e
  rw [e] at h
  have j := congrArg headAt (combined l)
  rw [head_advance] at j
  change headAt l<headAt (cutSeal l).1 at h
  omega

end
end GSH.Joining
