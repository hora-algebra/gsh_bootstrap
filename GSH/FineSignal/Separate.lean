module

public import GSH.FineSignal.Decision

@[expose] public section

set_option autoImplicit false
namespace GSH.FineSignal.Coupling
open Coarse Stages Multiple Ordinary
variable {L H : Type} {r δ : Int} {m d s k c : Nat}
variable {E : Fin s → Type} {U : Demand s}
variable {G : Dispatch E U δ k c} {S : Scale L H m r}
variable {P : Coupling G S d} {x y x' y' : P.Arm} {z v : Int}

/-- Separation near a translated grid, with a possible discrepancy
of one upper unit. Tolerance w can exceed the fine count radius. -/
theorem sep {w j : Int} (w₂ : 2≤w) (sx : Signed P.D x.α) (sy : Signed P.D y.α)
    (l : -1≤j) (u : j≤1)
    (near : Close P.N w (P.physical x+P.D*j) (P.physical y)) :
    Close P.A.W.N (w+1) x.a y.a ∧ Close S.N w x.α y.α := by
  obtain ⟨e,low,high,m⟩ := near.add_right (-y.α)
  unfold physical at m
  rw [show x.α+P.D*x.a+P.D*j+-y.α+e=x.α+-y.α+e+P.D*(x.a+j) by grind,
    show y.α+P.D*y.a+-y.α=0+P.D*y.a by omega] at m
  obtain ⟨b,a⟩ := Pack.split P.dp m
  have neg : Signed P.D (-y.α) := by unfold Signed at *;omega
  have bound := Pack.carry P.dp w₂ sx neg low high
  rw [Int.add_mul_ediv_left _ _ (Int.ne_of_gt P.dp),
      Int.add_mul_ediv_left _ _ (Int.ne_of_gt P.dp),Int.zero_ediv,Int.zero_add,
      Int.add_comm,Int.add_assoc] at a
  rw [Int.add_mul_emod_self_left,Int.add_mul_emod_self_left] at b
  have h : Close P.D w x.α y.α := by
    refine ⟨e,low,high,?_⟩
    rw [show x.α+e=x.α+-y.α+e+y.α by omega,Int.add_emod,b,←Int.add_emod,Int.zero_add]
  exact ⟨⟨j+(x.α+-y.α+e)/P.D,by omega,by omega,a⟩,h.reduce (S.factor _)⟩

theorem sameRight {w j : Int} (h : P.right x) (g : P.right y)
    (lo : -1≤j) (hi : j≤1) (w₂ : 2≤w) (max : w+5≤δ)
    (near : Close P.N w (P.physical x+P.D*j) (P.physical y)) : x.t=y.t :=
  Place.right_unique (by omega) (by omega) h.1 g.1
    (sep w₂ h.2.1.1 g.2.1.1 lo hi near).1

theorem far (P : Coupling G S d) : r+5≤δ := by
  have h := P.room
  have := S.A.pos
  unfold narrow at h
  omega

theorem sameRightFine {j : Int} (h : P.right x) (g : P.right y)
    (lo : -1≤j) (hi : j≤1)
    (near : Close P.N r (P.physical x+P.D*j) (P.physical y)) : P.Together x y := by
  have eq := sameRight h g lo hi S.A.pos P.far near
  refine ⟨eq,?_⟩
  have q := (sep S.A.pos h.2.1.1 g.2.1.1 lo hi near).2
  have left := h.2.1.2.1
  have right := g.2.1.2.1
  rw [←eq] at right
  generalize S.view (P.target x.t)=p at left right
  generalize x.e=e at left ⊢
  generalize y.e=f at right ⊢
  cases p <;> cases e <;> cases f <;>
    first | exact False.elim left | exact False.elim right | rfl | skip
  obtain ⟨_,a,u,v,l,ha,_⟩ := left
  obtain ⟨_,b,u',v',h,hb,_⟩ := right
  exact congrArg some (Scale.uniqueR l h (q.of_mod ha hb))

end GSH.FineSignal.Coupling
