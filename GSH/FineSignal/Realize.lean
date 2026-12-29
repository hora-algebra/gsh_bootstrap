module

public import GSH.FineSignal.Carry

@[expose] public section

/-!
Realizations of prescribed phases and bands at a given scalar.
Both physical uniqueness statements use the full preliminary
report before forgetting the clones.
-/
set_option autoImplicit false
namespace GSH.FineSignal.Scale
open Ordinary Pack
variable {L H : Type} {r : Int} {m : Nat}
variable (S : Scale L H m r)

theorem cover {z : Int} (hz : Digit S.N z) (a : L) (j : Fin 8) (i : Fin m) :
    ∃ t x y u v, S.A.label t=a ∧ S.band t=j ∧ S.phase t=(i:Int) ∧
    S.Lhs t x ∧ S.Rhs t y u v ∧ S.left t x+S.right t y u v=z := by
  obtain ⟨t,x,y,la,d,l,h,sum',_⟩ :=
    S.A.tuples.cover (S.decode z) (S.decoded z) a (j,i) [] (Nat.le_refl 0)
  have top : Digit 26 (z/S.Q) := by
    refine ⟨Int.ediv_nonneg hz.1 (Int.le_of_lt S.qp),?_⟩
    rw [Int.ediv_lt_iff_lt_mul S.qp,Int.mul_comm]
    exact hz.2
  change S.T at t
  change S.X at x y
  change S.A.G.aux t=(j,i) at d
  refine ⟨t,x,y,z%S.P-S.phase t,z/S.Q,la,congrArg Prod.fst d,
    congrArg (fun p => (p.2.val:Int)) d,⟨l,y,h⟩,⟨h,?_,top,x,l⟩,?_⟩
  · rw [Int.add_comm,Int.sub_add_cancel];exact rem S.pp z
  · rw [sum]
    erw [sum']
    rw [Int.add_comm (S.phase t),Int.sub_add_cancel,S.rep]

variable {S} {t t' : S.T} {x x' y y' : S.X} {u v u' v' z : Int}

theorem clash (ne : t≠t') (l : S.Lhs t x) (h : S.Rhs t' y u v)
    (near : Close S.N r (S.left t x+S.right t' y u v) z) :
    S.A.tuples.read (S.decode z)=some (S.A.tuples.label t,S.A.tuples.label t') :=
  S.A.tuples.cross ne l.1 h.1 (carry (repL l) (repR h) near)

theorem uniqueL (l : S.Lhs t x) (l' : S.Lhs t' x')
    (near : Close S.N r (S.left t x) (S.left t' x')) : t=t' := by
  apply Classical.byContradiction
  intro n
  obtain ⟨y,h⟩ := l'.2
  have right := (S.live l'.1 h).2
  have mixed := clash n l right (near.add_right _)
  rw [(diagonal l' right).2] at mixed
  obtain ⟨_,p,q⟩ := S.A.tuples.agree l'.1 h
  exact (q _).2 (p.symm.trans mixed)

theorem uniqueR (h : S.Rhs t y u v) (h' : S.Rhs t' y' u' v')
    (near : Close S.N r (S.right t y u v) (S.right t' y' u' v')) : t=t' := by
  apply Classical.byContradiction
  intro n
  obtain ⟨x,l⟩ := h.2.2.2
  have left := (S.live l h.1).1
  have e := near.symm.add_right (S.left t x)
  rw [Int.add_comm (S.right t' y' u' v'),Int.add_comm (S.right t y u v)] at e
  have mixed := clash n left h' e
  rw [(diagonal left h).2] at mixed
  obtain ⟨_,p,q⟩ := S.A.tuples.agree l h.1
  exact (q _).1 (p.symm.trans mixed)

end GSH.FineSignal.Scale
