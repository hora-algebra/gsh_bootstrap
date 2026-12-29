module

public import GSH.Mixed.Geom.RightList
public import GSH.Mixed.Geom.BreakMove

@[expose] public section

/-! Sharing an exact suffix, after two prefixes of possibly
different lengths. Absolute letter gaps are related by matching
their signed displacements from the two contact positions. -/
set_option autoImplicit false
namespace GSH.Mixed.Geom.Tape
open GSH.Avoider
open scoped Classical
noncomputable section

variable {α M V D : Type} {L d : Nat} {T : Action α M V}
  {t u v w r : Tape α M D d} {a b c k i j n x : Nat} {h : Kind}
  {trim : Fin (3*d+1)} {y : D}

theorem scan_later (T : Action α M V) (p q : Option M) (t : Tape α M D d) (pos : 0<i) :
    (scan T p t).1[i]? = (scan T q t).1[i]? := by
  induction t generalizing p q with
  | nil => rfl
  | cons s t ih =>
    cases s with
    | letter a => cases i with | zero => contradiction | succ _ => rfl
    | _ => apply ih

theorem base_later (T : Action α M V) (e : α) (u v : Tape α M D d) (pos : 0<i) :
    base T e (u++v) (headAt u+i) = base T e v i := by
  rw [base,base,decorated_append,List.getElem?_append_right
    (by rw [decorated_length]; unfold headAt; omega),decorated_length,
    show headAt u+i-(letters u).length=i by unfold headAt;omega]
  rw [scan_later _ _ none _ pos]
  rfl

structure Together (u v : Tape α M D d) (a b k : Nat) : Prop where
  share : ∃ l r w, u=l++w ∧ v=r++w ∧ headAt l=a+k ∧ headAt r=b+k

namespace Together
variable (same : Together u v a b k)
include same

theorem symm : Together v u b a k := by
  obtain ⟨l,r,w,left,right,x,y⟩ := same.share
  exact ⟨r,l,w,right,left,y,x⟩

theorem lengths : a+k ≤ headAt u ∧ b+k ≤ headAt v ∧ headAt u+b=headAt v+a := by
  obtain ⟨l,r,w,rfl,rfl,x,y⟩ := same.share
  unfold headAt at *
  simp only [letters_append,List.length_append]
  omega

theorem base (T : Action α M V) (e : α) (late : k < i) :
    Tape.base T e u (a+i) = Tape.base T e v (b+i) := by
  obtain ⟨l,r,w,rfl,rfl,x,y⟩ := same.share
  rw [show a+i=headAt l+(i-k) by omega,show b+i=headAt r+(i-k) by omega,
    base_later _ _ _ _ (by omega),base_later _ _ _ _ (by omega)]

theorem output (late : k<i) (seen : Finished u (a+i:Nat) h trim y r) :
    Finished v (b+i:Nat) h trim y r := by
  obtain ⟨l,q,w,rfl,rfl,x,y⟩ := same.share
  unfold headAt at x y
  rcases seen.split with ⟨_,old,_⟩|after
  · have := old.bounds
    unfold width at this
    omega
  have hit := after.prepend q
  rw [show width q+((a+i:Nat)-width l)=((b+i:Nat):Int) by unfold width;omega] at hit
  exact hit

theorem active (late : k<i) : Active u (a+i:Nat) ↔ Active v (b+i:Nat) := by
  constructor
  · rintro ⟨_,_,_,_,h,k⟩
    exact (same.output late h).active k
  · rintro ⟨_,_,_,_,h,k⟩
    exact (same.symm.output late h).active k

theorem bridge (T : Action α M V) (e : α) (late : k+3*d<i)
    (mark : Tape.bridge T e u (a+i)) : Tape.bridge T e v (b+i) := by
  obtain ⟨act,p,pos,small,c⟩ := mark
  refine ⟨(same.active (by omega)).mp act,p,pos,small,?_,?_⟩
  · intro j lo hi
    have z := same.base T e (i:=j-b) (by omega)
    rw [show b+(j-b)=j by omega] at z
    rw [←z]
    exact c.unmarked _ (by omega) (by omega)
  · intro j lo hi
    have z := same.base T e (i:=j-b) (by omega)
    have y := same.base T e (i:=j-b+p) (by omega)
    rw [show b+(j-b)=j by omega] at z
    rw [show b+(j-b+p)=j+p by omega,←Nat.add_assoc] at y
    rw [←z,←y,c.period _ (by omega) (by omega)]

theorem signal (T : Action α M V) (e : α) (late : k+3*d<i) :
    Tape.signal T e u (a+i) = Tape.signal T e v (b+i) := by
  have eq : Tape.bridge T e u (a+i) ↔ Tape.bridge T e v (b+i) :=
    ⟨same.bridge T e late,same.symm.bridge T e late⟩
  rw [Tape.signal,Tape.signal,eq,same.base T e (by omega)]

theorem port (late : k+10*d < i) (P : Port u (a+i)) :
    ∃ Q : Port v (b+i), P.x+b=Q.x+a ∧ P.k=Q.k ∧ P.j=Q.j ∧
      P.rest=Q.rest ∧ P.place+b=Q.place+a ∧ (P.forced ↔ Q.forced) := by
  have := P.lower
  have := P.upper
  let x := P.x-a
  have eq : P.x=a+x := by unfold x; omega
  have h := P.read
  rw [eq] at h
  let Q : Port v (b+i) :=
    ⟨b+x,_,_,_,_,same.output (by omega) h,P.active,by omega,by omega⟩
  refine ⟨Q,?_,rfl,rfl,rfl,?_,Iff.rfl⟩
  · change P.x+b=b+x+a
    omega
  · change P.x+min P.j.val (delay P.rest)+b=b+x+min P.j.val (delay P.rest)+a
    omega

end Together
end
end GSH.Mixed.Geom.Tape
