module

public import GSH.FineSignal.Separate

@[expose] public section

set_option autoImplicit false
namespace GSH.FineSignal.Coupling
open Coarse Stages Multiple Ordinary
variable {L H : Type} {r δ : Int} {m d s k c : Nat}
variable {E : Fin s → Type} {U : Demand s}
variable {G : Dispatch E U δ k c} {S : Scale L H m r}
variable {P : Coupling G S d} {x y x' y' : P.Arm} {z v : Int}

theorem sameLeft {w j : Int} (h : P.left x) (g : P.left y) (v : P.right y') (eq : y.t=y'.t)
    (lo : -1≤j) (hi : j≤1) (w₂ : 2≤w) (max : w+5≤δ)
    (near : Close P.N w (P.physical x+P.D*j) (P.physical y)) : x.t=y.t :=
  Place.left_unique (by omega) (by omega) h.1 g.1 (eq.symm ▸ v.1)
    (sep w₂ (basic_signed h.2.1.1) (basic_signed g.2.1.1) lo hi near).1

theorem sameLeftFine {j : Int} (h : P.left x) (g : P.left y) (v : P.right y') (e : y.t=y'.t)
    (lo : -1≤j) (hi : j≤1)
    (near : Close P.N r (P.physical x+P.D*j) (P.physical y)) : P.Together x y := by
  have eq := sameLeft h g v e lo hi S.A.pos P.far near
  refine ⟨eq,?_⟩
  have q := (sep S.A.pos (basic_signed h.2.1.1) (basic_signed g.2.1.1) lo hi near).2
  have left := h.2.1.2.1
  have right := g.2.1.2.1
  rw [←eq] at right
  generalize S.view (P.target x.t)=p at left right
  generalize x.e=e at left ⊢
  generalize y.e=f at right ⊢
  cases p <;> cases e <;> cases f <;>
    first | exact False.elim left | exact False.elim right | rfl | skip
  obtain ⟨_,a,l,ha,_⟩ := left
  obtain ⟨_,b,h,hb,_⟩ := right
  exact congrArg some (Scale.uniqueL l h (q.of_mod ha hb))

theorem known_tag (h : P.left x) (g : P.left y) (v : P.right y') (e : y.t=y'.t)
    (same : P.physical x=P.physical y) : P.Together x y := by
  apply sameLeftFine (j:=0) h g v e (by decide) (by decide)
  rw [Int.mul_zero,Int.add_zero,same]
  exact Close.refl (by have := S.A.pos;omega)

theorem readLeft (h : P.left x) :
    P.physical x/P.D=x.a ∧ P.physical x%P.D=x.α :=
  (Int.ediv_emod_unique P.dp).mpr ⟨rfl,h.2.1.1⟩

theorem fixed_left (h : P.left x) (g : P.left y)
    (same : P.physical x=P.physical y) : x.a=y.a ∧ x.α=y.α := by
  have f := readLeft h
  rw [same,(readLeft g).1,(readLeft g).2] at f
  exact ⟨f.1.symm,f.2.symm⟩

end GSH.FineSignal.Coupling
