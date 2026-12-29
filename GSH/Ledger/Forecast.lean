module

public import GSH.Ledger.Lists

@[expose] public section

/-!
Exact right-only computation in a matching active pair.
The auxiliary early forecast is evaluated just once. If it
names an informed group, that group cannot be the actual
one, so every queried supplementary total is known.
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

def viable (t : a.A) (y : L.Piece) :=
  20<L.marker (a.onA t)+y.addr ∧ L.marker (a.onA t)+y.addr<L.sizes.G-20

def forecast (t : a.A) (y : L.Piece) (k : Int) (h : H) :=
  L.viable t y ∧ p.announce t=some h ∧
  L.addr.clear (L.marker (a.onA t)+y.addr+k) ∧
  L.panels.mask y.aux (p.group h) (p.color h) 100

theorem visible {t : a.A}
    (l : L.Left (a.onA t) x) (g : L.Right (a.onA t) y)
    (free : allowed (p:=p) t) (lo : -10≤i) (hi : i≤10) (h : H) :
    L.J (L.lower (L.add x y)+i) h ↔ L.forecast t y i h := by
  obtain ⟨ok,legal⟩ := L.box l g.1
  let f := L.form (L.add x y)
  have addr : f.addr=L.marker (a.onA t)+y.addr := by
    change x.addr+y.addr=_
    rw [l.addr]
  by_cases e : f.away L.sizes
  · have vi : L.viable t y := by
      unfold viable
      rw [←addr]
      exact e
    have a₀ : L.fixed.dec f.active=block (L.add x y).main 0 := L.fixed.read (ok.1 0)
    have b₀ : L.signals.dec f.supp=(L.add x y).aux := L.signals.read ok.2
    have pre : p.guess (block (L.add x y).main 0)=p.announce t :=
      congrArg p.matchTag (a.visible l.tuple.1.1 g.1.tuple.1.1)
    have v : L.projection (L.lower (L.add x y)+i)=⟨f.addr+i,f.active,f.supp⟩ :=
      Sizes.shifted legal lo hi e.1 e.2
    rw [J,v,test,forecast]
    simp only [guess,indicate,a₀,b₀,pre,vi,addr,true_and]
    by_cases h₀ : p.announce t=some h
    · have off : ∀ u, p.role (a.onA t)=some u → p.group h≠p.group u := by
        intro u q
        rw [p.active] at q
        exact Ne.symm (free _ _ q h₀)
      exact and_congr Iff.rfl (and_congr Iff.rfl
        (L.panels.exact (h:=h) l.tuple.2.1 off _ _))
    · simp [h₀]
  · have fail : ¬L.viable t y := by
      unfold viable
      rw [←addr]
      exact e
    exact iff_of_false (fun q => q.2.1 none (Form.closeAddr legal e lo hi))
      (fun q => fail q.1)

def known {Q : Int} (d : Driver L.sizes Q) (t : a.A) (y : L.Piece)
    (b : Int) :=
  L.forecast t y (d.change (L.marker (a.onA t)+y.addr) (L.pad (a.onA t)+y.trunc) b)

theorem observed {Q b : Int} (d : Driver L.sizes Q) {t : a.A}
    (l : L.Left (a.onA t) x) (g : L.Right (a.onA t) y)
    (free : allowed (p:=p) t) (eq : w=Q*(L.form (L.add x y)).low L.sizes+b+j*L.sizes.B)
    (small : -(2*Q)≤b ∧ b≤2*Q) (h : H) :
    L.J (d.bank.read w) h ↔ L.known d t y b h := by
  obtain ⟨k,u,v,e,m⟩ := d.point (L.agreement l g) eq small
  have q := L.sizes.project_mod (i:=d.bank.read w)
    (j:=L.lower (L.add x y)+k) (by rw [e,Int.emod_emod];rfl)
  have tag : L.J (d.bank.read w)=L.J (L.lower (L.add x y)+k) := congrArg L.test q
  rw [tag,L.visible l g free (by omega) (by omega),known]
  by_cases j : L.viable t y
  · have hv : (L.form (L.add x y)).away L.sizes := by
      change 20<x.addr+y.addr ∧ x.addr+y.addr<L.sizes.G-20
      rw [l.addr];exact j
    specialize m hv
    change d.change (x.addr+y.addr) (x.trunc+y.trunc) b=k at m
    rw [l.addr,l.trunc] at m
    rw [m]
  · simp [forecast,j]

end Layout
end
end GSH.Ledger

