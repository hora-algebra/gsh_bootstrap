module

public import GSH.FineSignal.Bounds

@[expose] public section

/-!
Canonical interpretation of the integer and recovery of all
three blocks. In a diagonal every layer is exactly visible.
-/
set_option autoImplicit false
namespace GSH.FineSignal.Scale
open Ordinary Pack
open scoped Classical

variable {L H : Type} {r : Int} {m : Nat}
variable (S : Scale L H m r)

noncomputable def decode (z : Int) : S.X :=
  unpack S.A.base S.A.seq (z/S.P%S.W)

theorem decoded (z : Int) (i) : Digit (S.A.base.B i) (S.decode z i) :=
  unpack_valid S.A.base S.A.seq (z/S.P%S.W) i

theorem encoded (z : Int) : S.pack (S.decode z)=z/S.P%S.W :=
  unpack_value S.A.base S.A.nd (rem S.wp (z/S.P))

theorem same {z z' : Int} (eq : z%S.N=z'%S.N) : S.decode z=S.decode z' := by
  unfold decode
  rw [(Pack.split S.pp (Pack.split S.qp eq).1).2]

theorem periodic (z : Int) : S.decode (z%S.N)=S.decode z := S.same (Int.emod_emod ..)

theorem rep (z : Int) :
    z%S.P+S.P*S.pack (S.decode z)+S.Q*(z/S.Q)=z := by
  rw [encoded,Q,quot S.pp S.wp,Int.mul_assoc,Int.add_assoc,←Int.mul_add,
    Int.emod_add_mul_ediv,Int.emod_add_mul_ediv]

variable {S} {t : S.T} {x y : S.X} {u v : Int}

theorem sum (t : S.T) (x y : S.X) (u v : Int) :
    S.left t x+S.right t y u v=
      S.phase t+u+S.P*S.pack (valSum x y)+S.Q*v := by
  have add : S.pack (valSum x y)=S.pack x+S.pack y := Pack.add S.A.base x y S.A.seq
  unfold left right
  rw [add]
  grind

theorem diagonal (l : S.Lhs t x) (h : S.Rhs t y u v) :
    Digit S.N (S.left t x+S.right t y u v) ∧
    S.decode (S.left t x+S.right t y u v)=valSum x y := by
  have valid := (S.A.tuples.agree l.1 h.1).1
  rw [sum]
  refine ⟨combine S.qp (combine S.pp h.2.1 ?_) h.2.2.1,?_⟩
  · exact Pack.valid _ (x:=valSum x y) valid _
  funext i
  unfold decode
  apply unpack_unique S.A.base S.A.seq (x:=valSum x y) valid _ (S.A.every i)
  change S.pack (valSum x y)%S.W = (_/S.P%S.W)%S.W
  have e := (Pack.split S.pp (Int.add_mul_emod_self_left
    (S.phase t+u+S.P*S.pack (valSum x y)) S.Q v)).2
  rw [Int.emod_emod,e,Int.add_mul_ediv_left _ _ (Int.ne_of_gt S.pp),
    Int.ediv_eq_zero_of_lt h.2.1.1 h.2.1.2,Int.zero_add]

end GSH.FineSignal.Scale
