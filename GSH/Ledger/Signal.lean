module

public import GSH.Ledger.Choice

@[expose] public section

/-!
The shifted query tests the least digit of the auxiliary
projection, the unfiltered local reading of the active stage,
and the color test in the group named by that reading.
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

def projection (w : Int) := L.sizes.project w
def guess (d : Segment) := p.guess (L.fixed.dec d.active)
def indicate (d : Segment) (g : G) (c : C) (q : Int) :=
  L.panels.mask (L.signals.dec d.supp) g c q

def test (d : Segment) (h : H) :=
  L.guess d=some h ∧ L.addr.clear d.addr ∧
  L.indicate d (p.group h) (p.color h) 100

def J (w : Int) := L.test (L.projection w)

theorem unique {h h' : H} (e : L.J w h) (f : L.J w h') : h=h' :=
  Option.some.inj (e.1.symm.trans f.1)

def demand (w : Int) (g : G) (v : C) := L.indicate (L.projection w) g v 500
def offer (w : Int) (g : G) (v : C) := L.indicate (L.projection w) g v 1000

theorem four (w : Int) (g : G) : Mix.Small (L.offer w g) 4 := by
  exact L.panels.four _ _ _ (by decide)

def allowed (t : a.A) :=
  ∀ u v, p.target t=some u → p.announce t=some v → p.group u≠p.group v

def free (z : L.Piece) (e : E 0) :=
  ∀ u v, p.high e=some u → p.guess (block z.main 0)=some v → p.group u≠p.group v

theorem granted {t : a.A} {e : E 0} {j : Fin c} {b : U 0}
    (q : L.Request w 0 e b j t x y) (f : L.free (L.decode w) e) :
    allowed (p:=p) t := by
  obtain ⟨v,_,_,l,h,eq⟩ := q
  rw [←L.actual l h eq] at f
  have u : p.guess (block (L.add x y).main 0)=p.announce t :=
    congrArg p.matchTag (a.visible l.tuple.1.1 h.1.tuple.1.1)
  intro a' b' r s
  exact f a' b' (by rw [←v];exact r) (u.trans s)

def banned (t : a.T) (y : L.Piece) :=
  ∃ h, p.role t=some h ∧ L.addr.banned t y.addr

def avoid (w : Int) (t : a.T) :=
  L.addr.banned t ((L.decode w).addr-L.addr.book.addr t)

theorem cost (w : Int) : Mix.Small (L.avoid w) 2 := L.addr.cost _

theorem veto_loss (l : L.Left t x) (h : L.Right t y)
    (eq : L.encode x+L.encode y=w) (bad : L.banned t y) : L.avoid w t := by
  obtain ⟨a₀,c,d⟩ := bad
  have m : L.marker t=L.addr.book.addr t := by
    simp [marker,side,c,Address.val,Mix.Addresses.Book.atOpt,Mix.Addresses.value]
  rw [avoid,←L.actual l h eq]
  change L.addr.banned t (x.addr+y.addr-L.addr.book.addr t)
  rw [l.addr,m,show L.addr.book.addr t+y.addr-L.addr.book.addr t=y.addr by omega]
  exact d

end Layout
end
end GSH.Ledger

