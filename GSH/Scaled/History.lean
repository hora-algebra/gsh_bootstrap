module

public import GSH.Scaled.Transfer

@[expose] public section

/-!
The numeric guard order need only be known after the first
module. Thus it can be chosen as a function of the completed
inner part, without a bound on its size.
-/
set_option autoImplicit false
namespace GSH.Scaled
open Ordinary Stages
variable {σ : Int} {k n : Nat} {A : Type}

structure Seed (σ : Int) where
  D : Int
  pad : Int
  Q : Part → Int
  dp : 0<D
  pp : 0<pad
  qp : ∀ j, 0<Q j
  sp : 0<σ

namespace Seed
variable (S : Seed σ) (p : Parts (n+4))

def order := S.Q (p (inner n))

def orderAt (i : Index n) (h : History i) :=
  if e : 0<i.val then S.Q (h (inner n) e) else 1

theorem known (i : Index n) (e : 0<i.val) : S.orderAt i (past p i)=S.order p := by
  simp [orderAt,e,order,past]

theorem orderPos (i : Index n) (h : History i) : 0<S.orderAt i h := by
  unfold orderAt
  split
  · exact S.qp _
  · exact Int.zero_lt_one

def lengths (p : Parts (n+4)) (v : Nat) :=
  if e : v<n+4 then (p ⟨v,e⟩).width else 1

theorem lengthsPos (v : Nat) : 0<lengths p v := by
  unfold lengths
  split
  · exact Part.positive _
  · exact Int.zero_lt_one

def lengthsAt (i : Index n) (h : History i) (v : Nat) :=
  if e : v<i.val then (h ⟨v,by omega⟩ e).width else 1

theorem lengthsAtPos (i : Index n) (h : History i) (v : Nat) : 0<lengthsAt i h v := by
  unfold lengthsAt
  split
  · exact Part.positive _
  · exact Int.zero_lt_one

def sizes (k : Nat) (n : Nat) {q : Int} {w : Nat → Int} (qp : 0<q)
    (wp : ∀ v, 0<w v) : Scale σ k where
  w := fun j =>
    if j=0 then S.D*q*w 1*S.pad else w (position n j)
  pos := by
    intro j
    split
    · exact Int.mul_pos (Int.mul_pos (Int.mul_pos S.dp qp) (wp _)) S.pp
    · exact wp _
  tp := S.sp

def root (k : Nat) : Root σ k where
  a := S.sizes k n (q:=S.order p) (S.qp _) (lengthsPos p)
  D := S.D
  Q := S.order p
  first := lengths p 1
  dp := S.dp
  qp := S.qp _
  fp := lengthsPos p 1
  filled := Int.dvd_mul_right ..

theorem width (k : Nat) (i : Index n) :
    (S.root p k).width (index i)=(p i).width := by
  have e : lengths p (position n (index i))=(p i).width := by
    rw [back]
    simp [lengths,i.isLt]
  rw [←e]
  cases index i with
  | zero => simp [Root.width,root,position]
  | succ j =>
    rw [Root.width]
    simp only [root,sizes,Nat.succ_ne_zero,ite_false]

def transfer (k : Nat) : Transfer σ k p := ⟨S.root p k,S.width p k⟩

def preview (k : Nat) (i : Index n) (h : History i) : Scale σ k :=
  S.sizes k n (S.orderPos i h) (lengthsAtPos i h)

theorem previous (k : Nat) (f : Fin n) :
    limit (S.preview k (late f) (past p (late f))) (f.val+1)=
    ((S.root p k).a.lev (f.val+1)).d := by
  let b := S.preview k (late f) (past p (late f))
  let g := (S.root p k).a
  have known : S.orderAt (late f) (past p (late f))=S.order p :=
    S.known p (late f) (by simp [late])
  have mem (v : Nat) (e : v<f.val+2) :
      lengthsAt (late f) (past p (late f)) v=lengths p v := by
    have m : v<n+4 := by omega
    simp [lengthsAt,lengths,late,e,m,past]
  have eq (j : Nat) (e : j≤f.val) : b.w j=g.w j := by
    change (if j=0 then S.D*S.orderAt (late f) (past p (late f))*
      lengthsAt (late f) (past p (late f)) 1*S.pad
      else lengthsAt (late f) (past p (late f)) (position n j))=
      if j=0 then S.D*S.order p*lengths p 1*S.pad else lengths p (position n j)
    rw [known,mem 1 (by omega),mem (position n j) (by unfold position;grind)]
  obtain ⟨a,d⟩ := Ordinary.Scale.early eq
  change period b.init (b.lev f.val)=(g.lev (f.val+1)).d
  rw [a,d,(g.step f.val).period_eq]

end Seed
end GSH.Scaled

