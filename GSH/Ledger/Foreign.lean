module

public import GSH.Ledger.Proof

@[expose] public section

/-!
For a disagreement only signed bounds are used. In particular
the omission check, and all claimed fields of both tags, play
no role in the propagation to the ordinary report.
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

theorem crosses (l : L.Left t x) (h : L.RawR u y)
    (near : Close L.sizes.order 2 (L.encode x+L.encode y) w) :
    ∀ j, Close ((Stages.base a.P).B j) δ (x.main j+y.main j) ((L.decode w).main j) := by
  obtain ⟨m,_,n⟩ := travel (L.left_range l) (L.right_range h) near
  have d := L.tol
  have xl := a.R.lb l.tuple.1.1
  have yr := a.R.rb h.tuple.1.1
  rintro ⟨i,j⟩
  have e : i=0 ∨ i=1 := by omega
  rcases e with eq|eq
  · subst i
    have q := L.fixed.nearby (x:=block x.main 0) (y:=block y.main 0)
      (δ:=δ) (n:=(L.sizes.dec w).active) (by omega)
      (fun i => xl ⟨0,i⟩) (fun i => yr ⟨0,i⟩)
      (Multiple.loosen (by omega) m)
    have t : block (L.decode w).main 0=L.fixed.dec (L.sizes.dec w).active :=
      first_merge ..
    change Close _ _ _ (block (L.decode w).main 0 j)
    rw [t]
    exact q j
  · subst i
    have q := L.later.nearby (x:=block x.main 1) (y:=block y.main 1)
      (δ:=δ) (n:=(L.sizes.dec w).passive) (by omega)
      (fun i => xl ⟨1,i⟩) (fun i => yr ⟨1,i⟩)
      (Multiple.loosen (by omega) n)
    have t : block (L.decode w).main 1=L.later.dec (L.sizes.dec w).passive :=
      last_merge ..
    change Close _ _ _ (block (L.decode w).main 1 j)
    rw [t]
    exact q j

theorem unequal (d : t≠u) (l : L.Left t x) (h : L.Right u y)
    (near : Close L.sizes.order 2 (L.encode x+L.encode y) w) :
    L.read w=some (⟨t.1,a.R.label t.1 t.2⟩,⟨u.1,a.R.label u.1 u.2⟩) :=
  a.R.cross d l.tuple.1.1 h.1.tuple.1.1 (L.crosses l h.1 near)

end Layout
end
end GSH.Ledger

