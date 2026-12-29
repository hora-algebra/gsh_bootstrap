module

public import GSH.Pinning.Sweep

@[expose] public section

/-!
A single additional integer field describes all non-reporting
digits at once. Subtract the weighted sum of the canonical
reporting blocks. On an agreement with fixed guard-left data,
the difference is independent of the candidate left.
-/
set_option autoImplicit false
namespace GSH.Pinning
open Scaled Physical Stages FineSignal Coarse Ordinary
variable {s m c : Nat} {E : Fin s → Type} {U : Demand s} {δ : Int}
    {G : Multiple.Dispatch E U δ m c}

def add (f : Fin s → Int) : List (Fin s) → Int
| [] => 0
| a::l => f a+add f l

theorem change (f g : Fin s → Int) (i : Fin s) (h : ∀ j, j≠i → f j=g j)
    (l : List (Fin s)) (nd : l.Nodup) :
    add f l-add g l=if i∈l then f i-g i else 0 := by
  induction l with
  | nil => simp [add]
  | cons a l ih =>
    have n := List.nodup_cons.mp nd
    have z := ih n.2
    by_cases e : a=i
    · subst a
      rw [ite_eq_right n.1] at z
      rw [ite_eq_left List.mem_cons_self,add,add]
      omega
    · rw [add,add,h a e]
      simp only [List.mem_cons,Ne.symm e,false_or]
      omega

noncomputable def residue (P : Place G) (z : Int) :=
  z-add (fun j => P.W.q j*val (P.W.decode z) j) (List.finRange s)

noncomputable def field (P : Place G) (z : Int) : Option (Pos G.part) → Int
| none => residue P z
| some a => P.W.decode z a

theorem separate (P : Place G) {z z' : Int} (e : z≠z') :
    ∃ i, field P z i≠field P z' i := by
  apply Classical.byContradiction
  intro no
  have all : ∀ i, field P z i=field P z' i :=
    fun i => Classical.byContradiction (fun n => no ⟨i,n⟩)
  have same : P.W.decode z=P.W.decode z' := funext (fun i => all (some i))
  have r := all none
  rw [field,field,residue,residue,same] at r
  omega

variable {P : Place G} {t : P.T} {g a b h a' : Int}

theorem fixedResidue (l : P.L t g a) (v : P.L t g a') (r : P.R t h b) :
    residue P (a+b)=residue P (a'+b) := by
  obtain ⟨gl,x,lr,rfl⟩ := l
  obtain ⟨_,x',lv,rfl⟩ := v
  obtain ⟨rr,_,w,y,_,q,z,_,hit,eq⟩ := r
  have e := (Place.change lr q z gl rr hit eq).1
  have e' := (Place.change lv q z gl rr hit eq).1
  let f (x : P.X) := fun i => P.W.q i*val (valSum x y) i
  have same (i : Fin s) (n : i≠t.1) : f x i=f x' i := by
    unfold f
    rw [val_add,val_add,val_zero (G.foreign lr) n,val_zero (G.foreign lv) n]
  have sum := change (f x) (f x') t.1 same _ (Count.fin_nd s)
  rw [ite_eq_left (Count.fin_mem _)] at sum
  have coeff (x : P.X) : f x t.1=P.W.q t.1*(val x t.1+val y t.1) := by
    unfold f
    rw [val_add]
  rw [coeff,coeff,Int.mul_add,Int.mul_add] at sum
  rw [residue,residue,e,e']
  change P.value t x+g+b-add (f x) _=P.value t x'+g+b-add (f x') _
  unfold Place.value
  omega

theorem fixedDigit {i : Pos G.part} {g' : Int} (l : P.L t g a) (v : P.L t g' a')
    (r : P.R t h b) (same : ∀ x x', G.L t x → G.L t x' → x i=x' i) :
    P.W.decode (a+b) i=P.W.decode (a'+b) i := by
  obtain ⟨gl,x,lr,rfl⟩ := l
  obtain ⟨gv,x',lv,rfl⟩ := v
  obtain ⟨rr,_,w,y,_,q,z,_,hit,eq⟩ := r
  rw [(Place.change lr q z gl rr hit eq).1,(Place.change lv q z gv rr hit eq).1]
  exact congrArg (fun z => z+y i) (same x x' lr lv)

end GSH.Pinning

