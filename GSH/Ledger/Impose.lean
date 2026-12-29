module

public import GSH.Ledger.Signal

@[expose] public section

/-!
An active mismatch with the same complete informed high
tag forces exactly the candidate of that tag. No filtered
result or auxiliary agreement is used here.
-/
set_option autoImplicit false
namespace GSH.Ledger
open Stages LowPulse Reservoir Pack
variable {k c : Nat} {δ : Int} {E U : Fin 2 → Type} {D : Demand 2}
    {a : Ready E D δ k c} {H G C : Type} {p : LowPulse.Keys a H G C}
    {r : Payload a U}

noncomputable section
open Classical
namespace Layout
variable (L : Layout p r)
    {x y z : L.Piece} {t u : a.T} {f : Form} {w v i j : Int}

theorem from_active {t u : a.A} {h : H} (different : t≠u)
    (first : p.target t=some h) (last : p.target u=some h)
    (l : L.Left (a.onA t) x) (g : L.Right (a.onA u) y)
    (clear : ¬L.banned (a.onA u) y)
    (near : Close L.sizes.N 10 (L.lower x+L.lower y) w) :
    L.J w h := by
  obtain ⟨d,e,f⟩ := Sizes.near_project (L.left_range l) (L.right_range g.1) near
  have d₀ := a.R.lb l.tuple.1.1
  have d₁ := a.R.rb g.1.tuple.1.1
  have u₀ := L.tol
  have box := L.fixed.nearby (x:=block x.main 0) (y:=block y.main 0)
      (δ:=δ) (n:=(L.sizes.project w).active) (by omega)
      (fun i => d₀ ⟨0,i⟩) (fun i => d₁ ⟨0,i⟩)
      (Multiple.loosen u₀ e)
  refine ⟨?_,?_,?_⟩
  · have c := a.changed different l.tuple.1.1 g.1.tuple.1.1 box
    change p.matchTag (a.parse _)=_
    rw [projection,c,LowPulse.Keys.matchTag]
    unfold LowPulse.Keys.target at first last
    rw [first,last,ite_eq_left rfl]
  · have neq : a.onA t≠a.onA u := by
      intro eq
      have k : HEq t u := (Sigma.mk.inj eq).2
      exact different (eq_of_heq k)
    have ad : Close L.addr.B 10 (L.addr.book.addr (a.onA t)+y.addr)
        (L.sizes.project w).addr := by
      rw [← L.mark_active first,←l.addr]
      exact d
    exact L.addr.clear_off neq
      (fun b => clear ⟨h,(p.active u).trans last,b⟩) ad
  · have sx := L.panels.boundL l.tuple.2.1
    have sy := L.panels.boundR g.1.tuple.2.1
    exact L.panels.force different first last l.tuple.2.1 g.1.tuple.2.1
      (L.signals.nearby (n:=(L.sizes.project w).supp) (δ:=100)
        (by decide) sx sy (Multiple.loosen (by decide) f))

theorem excludes_near {h : H} {b : Option a.T}
    (near : Close L.addr.B 200 (L.addr.val b) (L.projection w).addr) :
    ¬L.J w h := fun g => g.2.1 b near.symm

theorem excludes_left {h : H} (l : L.Left t x)
    (near : Close L.sizes.N 5 (L.lower x) w) : ¬L.J w h := by
  apply L.excludes_near (b:=side (p:=p) t)
  have k := near.reduce L.sizes.sub
  have s : L.lower x=x.addr+L.sizes.G*(L.form x).rest L.sizes := rfl
  obtain ⟨e,b,c,g⟩ := k
  rw [s,show x.addr+L.sizes.G*(L.form x).rest L.sizes+e=
      x.addr+e+L.sizes.G*(L.form x).rest L.sizes by omega,
      Int.add_mul_emod_self_left,l.addr] at g
  exact ⟨e,by omega,by omega,g.trans (Int.emod_emod ..).symm⟩

theorem excludes_zero {h : H} (near : Close L.sizes.N 5 0 w) : ¬L.J w h := by
  apply L.excludes_near (b:=none)
  obtain ⟨e,b,c,g⟩ := near.reduce L.sizes.sub
  exact ⟨e,by omega,by omega,g.trans (Int.emod_emod ..).symm⟩

end Layout
end
end GSH.Ledger

