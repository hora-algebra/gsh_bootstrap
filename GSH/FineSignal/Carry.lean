module

public import GSH.FineSignal.Decode

@[expose] public section

/-!
An integer arm of a contact is represented either by a signed
fine tuple or by the canonical tuple of its passive residue.
The same carry bound applies in all four combinations.
-/
set_option autoImplicit false
namespace GSH.FineSignal.Scale
open Ordinary Pack
open scoped Classical

variable {L H : Type} {r : Int} {m : Nat}
variable (S : Scale L H m r)
def Rep (a : Int) (x : S.X) :=
  (∀ i, Signed (S.A.base.B i) (x i)) ∧
  ∃ u v, Signed S.P u ∧ a=u+S.P*S.pack x+S.Q*v

theorem passive (a : Int) : S.Rep a (S.decode a) := by
  refine ⟨fun i => ?_,a%S.P,a/S.Q,?_,(S.rep _).symm⟩
  · have := S.A.base.pos i
    obtain ⟨_,_⟩ := S.decoded a i
    unfold Signed;omega
  · have := S.pp
    obtain ⟨_,_⟩ := rem S.pp a
    unfold Signed;omega

variable {S} {t : S.T} {x y : S.X} {u v a b z : Int}

theorem Rep.replace (rep : S.Rep a x) (eq : b%S.N=a%S.N) : S.Rep b x := by
  obtain ⟨s,u,v,w,f⟩ := rep
  obtain ⟨i,i'⟩ := emod_decomp S.np eq
  refine ⟨s,u,v+26*i,w,?_⟩
  rw [i',f,N]
  grind

theorem repL (l : S.Lhs t x) : S.Rep (S.left t x) x :=
  ⟨S.A.tuples.lb l.1,S.phase t,_,S.ps t,rfl⟩

theorem repR (h : S.Rhs t y u v) : S.Rep (S.right t y u v) y :=
  ⟨S.A.tuples.rb h.1,u,_,S.us h.2.1,rfl⟩

theorem carry (x' : S.Rep a x) (y' : S.Rep b y) (near : Close S.N r (a+b) z) (i) :
    Close (S.A.base.B i) r (x i+y i) (S.decode z i) := by
  obtain ⟨l,p,q,f,pa⟩ := x'
  obtain ⟨h,u,v,g,ub⟩ := y'
  obtain ⟨e,e₁,e₂,eq⟩ := near
  have n := (Pack.split S.pp (Pack.split S.qp eq).1).2
  have t : a+b+e=p+u+e+S.P*(S.pack x+S.pack y+S.W*(q+v)) := by
    rw [pa,ub,Q]
    grind
  rw [t,Int.add_mul_ediv_left _ _ (Int.ne_of_gt S.pp),←Int.add_assoc,
    Int.add_mul_emod_self_left,Int.add_comm] at n
  have low := Pack.carry S.pp S.A.pos f g e₁ e₂
  unfold decode
  exact Pack.nearby S.A.base S.A.pos l h
    (z:=z/S.P%S.W) ⟨_,low.1,low.2,n.trans (Int.emod_emod ..).symm⟩ (S.A.every i)

end GSH.FineSignal.Scale
