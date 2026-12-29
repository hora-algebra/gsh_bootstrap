module

public import GSH.Scaled.Offer
public import GSH.Pinning.Interface

@[expose] public section

/-!
Two additional guard digits. A calibrated least digit stores a
freely chosen residue on the left. A top digit with fixed left 1
and radix 3 turns the whole left guard into an unsigned number.
It costs no desired sum, even at a scalar equal to zero.
-/
set_option autoImplicit false
namespace GSH.Pinning
open Coarse Ordinary

def Covers {Q : Int} (A : Guard Q) (z : Int) :=
  ∃ g h, A.L g ∧ A.R h ∧ g+h=z

def Full {Q : Int} (A : Guard Q) := ∀ z, Digit Q z → Covers A z

def pin {Q : Int} (A : Guard Q) (u : Int) : Guard Q where
  L := fun g => A.L g ∧ g=u
  R := A.R
  bound := fun h => A.bound h.1
  good := fun a b => A.good a.1 b

def trivialGuard (Q : Int) (p : 0<Q) : Guard Q where
  L := fun g => g=0
  R := Digit Q
  bound := by rintro g rfl; exact ⟨by omega,p⟩
  good := by rintro g h rfl hh;rwa [Int.zero_add]

theorem trivialFull (Q : Int) (p : 0<Q) : Full (trivialGuard Q p) :=
  fun z h => ⟨0,z,rfl,h,Int.zero_add z⟩

variable {Q Φ g h u z : Int}

/-- The bottom digit fixes the left residue. -/
def lower (A : Guard Q) (fp : 0<Φ) (s : Digit Φ u) : Guard (Φ*Q) where
  L := fun g => ∃ a, A.L a ∧ g=u+Φ*a
  R := fun h => ∃ b v, A.R b ∧ Digit Φ (u+v) ∧ h=v+Φ*b
  bound := by
    rintro _ ⟨a,ok,rfl⟩
    have l := Int.mul_lt_mul_of_pos_left (A.bound ok).1 fp
    have r := Int.mul_le_mul_of_nonneg_left (show a+1≤Q from (A.bound ok).2) (Int.le_of_lt fp)
    rw [Int.mul_neg] at l
    rw [Int.mul_add,Int.mul_one] at r
    unfold Digit at s
    unfold Signed
    omega
  good := by
    rintro _ _ ⟨a,v,rfl⟩ ⟨b,y,w,d,rfl⟩
    rw [show u+Φ*a+(y+Φ*b)=(u+y)+Φ*(a+b) by grind]
    exact combine fp d (A.good v w)

theorem lowerCover {A : Guard Q} (fp : 0<Φ) (s : Digit Φ u)
    (w : Covers A (z/Φ)) : Covers (lower A fp s) z := by
  obtain ⟨a,b,v,y,sum⟩ := w
  refine ⟨u+Φ*a,(z%Φ-u)+Φ*b,⟨a,v,rfl⟩,⟨b,z%Φ-u,y,?_,rfl⟩,?_⟩
  · rw [show u+(z%Φ-u)=z%Φ by omega]
    exact rem fp _
  · rw [show u+Φ*a+(z%Φ-u+Φ*b)=z%Φ+Φ*(a+b) by grind,sum,Int.emod_add_mul_ediv]

/-- Shift all permitted left fields to the interior of a threefold radix. -/
def upper (A : Guard Q) (qp : 0<Q) : Guard (Q*3) where
  L := fun g => ∃ a, A.L a ∧ g=Q+a
  R := fun h => ∃ b v, A.R b ∧ Digit 3 v ∧ h=b+Q*(v-1)
  bound := by
    rintro _ ⟨a,d,rfl⟩
    have e := A.bound d
    unfold Signed at *
    omega
  good := by
    rintro _ _ ⟨a,e,rfl⟩ ⟨b,v,f,h,rfl⟩
    rw [show Q+a+(b+Q*(v-1))=a+b+Q*v by grind]
    exact combine qp (A.good e f) h

theorem upperCover {A : Guard Q} (qp : 0<Q)
    (d : Digit (Q*3) z) (w : Covers A (z%Q)) : Covers (upper A qp) z := by
  obtain ⟨a,b,v,y,sum⟩ := w
  have hi : Digit 3 (z/Q) := by
    refine ⟨Int.ediv_nonneg d.1 (Int.le_of_lt qp),?_⟩
    rw [Int.ediv_lt_iff_lt_mul qp,Int.mul_comm]
    exact d.2
  refine ⟨Q+a,b+Q*(z/Q-1),⟨a,v,rfl⟩,⟨b,z/Q,y,hi,rfl⟩,?_⟩
  rw [show Q+a+(b+Q*(z/Q-1))=a+b+Q*(z/Q) by grind,sum,Int.emod_add_mul_ediv]

def guarded (A : Guard Q) (fp : 0<Φ) (qp : 0<Q) (u : Int) : Guard (Φ*Q*3) :=
  upper (lower A fp (rem fp u)) (Int.mul_pos fp qp)

def target (Φ Q z : Int) := (z%(Φ*Q))/Φ

theorem target_ok (fp : 0<Φ) (qp : 0<Q) (z : Int) : Digit Q (target Φ Q z) := by
  unfold target
  have e := rem (Int.mul_pos fp qp) z
  refine ⟨Int.ediv_nonneg e.1 (Int.le_of_lt fp),?_⟩
  rw [Int.ediv_lt_iff_lt_mul fp,Int.mul_comm Q Φ]
  exact e.2

theorem guardCover {A : Guard Q} (fp : 0<Φ) (qp : 0<Q) (u : Int)
    (d : Digit (Φ*Q*3) z) (w : Covers A (target Φ Q z)) :
    Covers (guarded A fp qp u) z :=
  upperCover _ d (lowerCover _ _ w)

theorem guardLeft {A : Guard Q} {fp : 0<Φ} {qp : 0<Q}
    (l : (guarded A fp qp u).L g) :
    Digit (Φ*Q*3) g ∧ g%Φ=u%Φ ∧ ∃ a, A.L a ∧ g=Φ*Q+(u%Φ+Φ*a) := by
  obtain ⟨_,⟨a,ok,rfl⟩,rfl⟩ := l
  have h : (lower A fp (rem fp u)).L (u%Φ+Φ*a) := ⟨_,ok,rfl⟩
  have d := (lower A fp (rem fp u)).bound h
  have := Int.mul_pos fp qp
  refine ⟨?_,?_,a,ok,rfl⟩
  · unfold Signed at d
    unfold Digit
    omega
  · rw [Int.add_comm,Int.add_mul_emod_self_left,Int.add_mul_emod_self_left,Int.emod_emod]

theorem guardRight {A : Guard Q} {fp : 0<Φ} {qp : 0<Q}
    (l : (guarded A fp qp u).R h) :
    ∃ b v y, A.R b ∧ Digit Φ (u%Φ+v) ∧ Digit 3 y ∧ h=v+Φ*b+Φ*Q*(y-1) := by
  obtain ⟨_,y,⟨b,v,ok,d,rfl⟩,e,rfl⟩ := l
  exact ⟨b,v,y,ok,d,e,rfl⟩

end GSH.Pinning

