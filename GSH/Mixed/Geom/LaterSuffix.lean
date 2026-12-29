module

public import GSH.Mixed.Geom.ParallelOrbit
public import GSH.Mixed.Geom.QuietInterval

@[expose] public section

/-! A common literal suffix, with independent open histories
of arbitrary lengths. Its bases are ordinary letter coordinates. -/
set_option autoImplicit false
namespace GSH.Mixed.Cold
open GSH.Avoider GSH.Recall GSH.Mixed.Geom Geom.Tape
open scoped Classical
noncomputable section

variable {α M V D : Type} {L : Nat} {g : RawScale} {T : Action α M V}
  {R : Raw α g} {s : GSH.Sites.Scale} {C : Code α M}
  {t u v w l r l' r' : Geom.Tape α M D g.d} {a b i j k n m p q z : Nat}
  {F : Almanac T R s C L D} {f : Frame α M D g.d}

variable {x y i' j' z' : Nat}


/-- The last shared suffix can be used on the physical tape even
    when an earlier seal has been processed. Only the two current
    stopping points enter the translated site comparisons. -/
structure TailWitness (F : Almanac T R s C L D)
    (l r w : Geom.Tape α M D g.d) (k : Nat) : Prop where
  final : F.Final
  last : Boundary.AtLast F
  old : WellFormed L (l++w)
  new : WellFormed L (r++w)
  tail : WellFormed L w
  receiving : Receiving (F.actual (l++w) old) (F.actual (r++w) new) l r w k

namespace TailWitness
variable (h : TailWitness F l r w k)
include h

theorem symm : TailWitness F r l w k :=
  ⟨h.final,h.last,h.new,h.old,h.tail,h.receiving.symm⟩

theorem rel : F.o (r++w)=F.o (l++w)+((headAt r:Int)-headAt l) := by
  rw [h.last,h.last,head_advance,head_advance];omega

theorem boundary : Boundary.Suffix F (l++w) (r++w) (headAt l) (headAt r) :=
  ⟨h.old,h.new,h.rel,fun _ => observed_append h.tail l r F.space,h.receiving.shield⟩

theorem later (after : prospect s k w<i) :
    (F.line (l++w)).post (headAt l+i)=(F.line (r++w)).post (headAt r+i) :=
  h.receiving.posts after

theorem steps (after : prospect s k w≤i) (n : Nat) :
    (F.line (l++w)).chart.step (headAt l+i) n+headAt r=
      (F.line (r++w)).chart.step (headAt r+i) n+headAt l :=
  h.receiving.steps (P:=F.P) (o:=F.o (l++w)) (o':=F.o (r++w)) rfl rfl h.rel after n

end TailWitness

def Late (F : Almanac T R s C L D)
    (t u : Geom.Tape α M D g.d) (x y : Nat) :=
  ∃ l r w, t=l++w ∧ u=r++w ∧ headAt l=x ∧ headAt r=y ∧ TailWitness F l r w (3*g.d)

theorem LowParallel.late (h : LowParallel F l r w k) :
    Late F (l++w) (r++w) (headAt l) (headAt r) :=
  ⟨l,r,w,rfl,rfl,rfl,rfl,h.final,h.last,h.old,h.new,h.tail,
    rfl,rfl,pending_le _,pending_le _,h.receiving.left,h.receiving.right,h.receiving.stop⟩

namespace Late

theorem of_append (fin : F.Final) (last : Boundary.AtLast F) (old : History L l)
    (new : History L r) (wf : WellFormed L w) :
    Late F (l++w) (r++w) (headAt l) (headAt r) :=
  LowParallel.late (k:=3*g.d) ⟨fin,last,old,new,wf,pending_le _,pending_le _⟩

variable (h : Late F t u x y)
include h

theorem symm : Late F u t y x := by
  obtain ⟨l,r,w,rfl,rfl,rfl,rfl,both⟩ := h
  exact ⟨r,l,w,rfl,rfl,rfl,rfl,both.symm⟩

theorem suffix : Boundary.Suffix F t u x y := by
  obtain ⟨_,_,_,rfl,rfl,rfl,rfl,both⟩ := h
  exact both.boundary

theorem stop : F.stop t+y=F.stop u+x := h.suffix.shield.stop
theorem size : headAt t+y=headAt u+x := h.suffix.shield.full
theorem old : WellFormed L t := h.suffix.ha
theorem new : WellFormed L u := h.suffix.hb
theorem left : x≤(F.line t).bound := h.suffix.shield.left
theorem right : y≤(F.line u).bound := h.suffix.shield.right
theorem fin : F.Final := by obtain ⟨_,_,_,_,_,_,_,v⟩ := h;exact v.final

theorem live (eq : i+y=i'+x) : i<F.stop t ↔ i'<F.stop u := by
  have := h.stop;omega

theorem past (eq : i+y=i'+x) (pos : x<i) :
    observed T R t i=observed T R u i' := by
  have := h.suffix.seen (i-x) (by omega)
  rwa [show x+(i-x)=i by omega,show y+(i-x)=i' by omega] at this

theorem segment (eq : i+y=i'+x) (eq' : j+y=j'+x) (pos : x<i) (last : x<j) :
    between t i j=between u i' j' := by
  obtain ⟨l,r,_,rfl,rfl,rfl,rfl,_⟩ := h
  rw [between_near pos last,between_near (by omega) (by omega),
    show i-headAt l=i'-headAt r by omega,show j-headAt l=j'-headAt r by omega]

end Late
end
end GSH.Mixed.Cold
