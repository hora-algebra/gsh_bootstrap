module

public import GSH.LowPulse.Read

@[expose] public section

/-! Directed bits give the strict density bound for the color mask. -/
set_option autoImplicit false
namespace GSH.LowPulse.Keys
open Signals Pack Count
variable {k c : Nat} {δ : Int} {E : Fin 2 → Type} {D : Stages.Demand 2}
    {a : Ready E D δ k c} {H G C : Type} (p : Keys a H G C)
    {x y z : p.X} {t u : a.T} {h : H} {g : G}
noncomputable section
open Classical

theorem enlarge {r d t : Int} {v : C} (b : r+d≤t) (k : t≤2000)
    (near : ∀ j, Close p.pal.B d (x (g,j)) (z (g,j))) (hit : p.hit x g v r) :
    p.hit z g v t := by
  obtain ⟨rk,u⟩ := hit
  refine ⟨k,Multiple.popular_incl ?_ u⟩
  intro j f
  have e : Close p.pal.B r (p.pal.mark v) (x (g,j)) :=
    Multiple.classify_hit (M:=p.narrow r rk) f
  exact classify_eq (p.narrow t k) (Multiple.loosen b (e.trans (near j)))

theorem force {t u : a.A} (different : t≠u)
    (first : p.target t=some h) (last : p.target u=some h)
    (l : p.left (a.onA t) x) (r : p.right (a.onA u) y)
    (near : ∀ i, Close p.pal.B 100 (x i+y i) (z i)) :
    p.hit z (p.group h) (p.color h) 100 := by
  refine ⟨by decide,diff_implies ?_ (a.separated different)⟩
  intro j i k
  have e := near (p.group h,j)
  rw [p.zerobit l ((p.active t).trans first) ((p.first t j).trans i),Int.zero_add,
    p.onebit r ((p.active u).trans last) ((p.first u j).trans k)] at e
  exact classify_eq (p.narrow 100 (by decide)) e

end
end GSH.LowPulse.Keys

