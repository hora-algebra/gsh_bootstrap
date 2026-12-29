module

public import GSH.FineSignal.Remainder

@[expose] public section

/-!
A fixed choice of the upper remainder digit supports every
phase in every fine band. The right predicate accepts all
unilateral variations of the left at this chosen tag.
-/
set_option autoImplicit false
namespace GSH.FineSignal.Scale
open Ordinary Pack
variable {L H : Type} {r : Int} {m d : Nat}
variable {S : Scale L H m r} {a b z : Int} {t : S.T} {k : S.Pin} {l : L}

theorem upper (i : Fin d) : Digit (d:Int) (i.val:Int) := by
  have := i.isLt
  unfold Digit;omega

theorem high (hz : Digit (S.stride d) z) : Digit (d:Int) (z/S.N) := by
  refine ⟨Int.ediv_nonneg hz.1 (Int.le_of_lt S.np),?_⟩
  rw [Int.ediv_lt_iff_lt_mul S.np,Int.mul_comm]
  exact hz.2

theorem above {i : Fin d} (h : S.preL (.inl (l,k,i)) (some t) a) :
    ∃ x, S.Lhs t x ∧ a=S.left t x+S.N*i.val := by
  obtain ⟨_,x,hx,ea,_⟩ := show S.Left (.inl (l,k)) (some t) a from h.2.1
  have v := lb hx
  rw [Int.emod_eq_of_lt v.1 v.2] at ea
  have q : a/S.N=i.val := h.2.2
  refine ⟨x,hx,?_⟩
  rw [←q,←ea,Int.emod_add_mul_ediv]

theorem makeActive {i : Fin d} {x y : S.X} {u v : Int}
    (hz : Digit (S.stride d) z) (lab : S.A.label t=l)
    (left : S.Lhs t x) (right : S.Rhs t y u v)
    (sum : S.left t x+S.right t y u v=z%S.N) (ok : S.admissible z l) :
    let p : S.Plan d := .inl (l,S.pin z,i)
    let a := S.left t x+S.N*i.val
    S.preL p (some t) a ∧ S.preR p (some t) (z-a) := by
  let a := S.left t x+S.N*i.val
  have lrange := lb left
  have arange : Digit (S.stride d) a := combine S.np lrange (upper i)
  have b : z-a=S.right t y u v+S.N*(z/S.N-i.val) := by
    have := Int.emod_add_mul_ediv z S.N
    unfold a;rw [Int.mul_sub];omega
  have gate : S.admissible (z%S.N) l := by unfold admissible;rw [S.periodic];exact ok
  have f := chosen (a:=a) (b:=z-a) lab left right sum
    (Int.add_mul_emod_self_left ..) (by rw [b,Int.add_mul_emod_self_left]) gate
  rw [show S.pin (z%S.N)=S.pin z by unfold pin;simp] at f
  refine ⟨⟨arange,f.1,?_⟩,?_,f.2,?_,trivial⟩
  · change a/S.N=i.val
    unfold a
    rw [Int.add_mul_ediv_left _ _ (Int.ne_of_gt S.np),
      Int.ediv_eq_zero_of_lt lrange.1 lrange.2,Int.zero_add]
  · change Signed (S.stride d) (z-a)
    unfold Signed;unfold Digit at hz arange;omega
  · intro a' w
    obtain ⟨x',l',ea⟩ := above w
    have digit := combine S.np (diagonal l' right).1 (high hz)
    change Digit (S.stride d) (a'+(z-a))
    rw [ea,b,show S.left t x'+S.N*i.val+(S.right t y u v+S.N*(z/S.N-i.val))=
      S.left t x'+S.right t y u v+S.N*(z/S.N) by grind]
    exact digit


theorem active (hz : Digit (S.stride d) z) (ok : S.admissible z l)
    (i : Fin d) (j : Fin 8) (f : Fin m) :
    let p : S.Plan d := .inl (l,S.pin z,i)
    ∃ t a, S.preL p (some t) a ∧ S.preR p (some t) (z-a) ∧
      S.zone j (a-S.N*i.val) ∧ (a-S.N*i.val)%(m:Int)=f.val := by
  obtain ⟨t,x,y,u,v,lab,band,phase,left,right,sum⟩ := S.cover (rem S.np z) l j f
  have real := makeActive (i:=i) hz lab left right sum ok
  refine ⟨t,_,real.1,real.2,?_⟩
  rw [Int.add_sub_cancel,←band,phase_exact,phase]
  exact ⟨lies left,rfl⟩

end GSH.FineSignal.Scale
