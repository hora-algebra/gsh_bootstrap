module

public import GSH.GuardScale.Slots

@[expose] public section

/-!
The formula for an actual signed angular summand. The
component at the guard is extracted from the agreement
or disagreement witnesses, with no type restrictions.
-/
set_option autoImplicit false
namespace GSH.GuardScale
noncomputable section
open Classical GuardBook Pack Pinning
variable {A P R E L : Type} {w : Schema A P R} {n k : Nat} {τ : Int}
    {G : Config E n τ} {B : Assembly G L k}

namespace Binding
variable (H : Binding G w) (B : Assembly G L k)
    {x y z α β a b : Int} {t : B.T}
variable {u v : B.W.P.Arm} {l r l' r' : Field B A P R}


theorem rawL (h : B.W.P.left u) :
    u.a%B.Q=u.g%B.Q := by
  obtain ⟨_,j,_,e⟩ := h.1
  rw [←e,Int.add_emod,Int.emod_eq_zero_of_dvd (show B.Q∣B.W.P.A.value u.t j from B.W.P.A.root _ _),
      Int.zero_add,Int.emod_emod]

theorem rawR (h : B.W.P.right v) :
    v.a%B.Q=v.g%B.Q := by
  obtain ⟨_,d,i,_,_,_,_,_,e,_⟩ := h.1
  have root : B.Q∣B.W.P.A.value v.t i := B.W.P.A.root ..
  have q : (B.W.P.A.value v.t i+d+v.a)%B.Q=d+v.g := e
  have l := Int.emod_add_mul_ediv (B.W.P.A.value v.t i+d+v.a) B.Q
  rw [q] at l
  obtain ⟨j,k⟩ := root
  let f := (B.W.P.A.value v.t i+d+v.a)/B.Q-j
  have r : v.a=v.g+B.Q*f := by
    unfold f
    rw [Int.mul_sub]
    omega
  rw [r,Int.add_mul_emod_self_left]

theorem cellL (h : B.W.P.left u) (g : H.Left B u.t u.g l) :
    (H.W B).element (B.W.P.physical u) l := by
  obtain ⟨a,_,_,eq⟩ := g
  have e := rawL B h
  rw [H.base] at e
  exact ⟨left_range a,((west (Ordinary.rem G.fp _) eq).relocate e).extend G.pos
    (lower h.2.1.1)⟩

theorem cellR (h : B.W.P.right v) (g : H.Right B v.t v.g r) :
    (H.W B).element (B.W.P.physical v) r := by
  obtain ⟨a,d,j,f,eq⟩ := g
  have e := rawR B h
  rw [H.base] at e
  exact ⟨right_range a,((east (Ordinary.rem G.fp _) f eq).relocate e).extend G.pos
    h.2.1.1⟩

theorem total (h : B.W.P.left u) (g : B.W.P.right v) (same : u.t=v.t)
    (d : Digit G.D (u.α+v.α))
    (a : H.Left B u.t u.g l) (b : H.Right B v.t v.g r) :
    valSum l r=(H.W B).digits (B.W.P.physical u+B.W.P.physical v) := by
  have t : (u.a+v.a)%B.Q=u.g+v.g := (FineSignal.Coupling.angular h g same).2.1
  rw [H.base] at t
  obtain ⟨f,z,i,y,w⟩ := b
  rw [←same] at y f
  refine (H.W B).exact a.1 f ?_
  exact equals G.fp G.pos t a.2.2.2 w y d

end Binding
end
end GSH.GuardScale

