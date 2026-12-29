module

public import GSH.Ledger.Pieces

@[expose] public section

/-!
The two list radii are intentionally separated. A radius
500 indication at a physical receiver is covered by the
list chosen at the common origin. In the reverse direction,
every live candidate is picked up at radius 500.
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

def Linked (w v : Int) (g : G) :=
  ∀ i j, Close p.pal.B 10 (L.aux v (i,g,j)) (L.aux w (i,g,j))

theorem shifted {g : G} (l : L.Left t x) (away : ∀ h, p.role t=some h → g≠p.group h)
    (near : Close L.sizes.N 5 (L.lower x+v) w) : L.Linked w v g := by
  intro i j
  have e := L.into x.aux (L.left_range l)
    (L.panels.boundL l.tuple.2.1) rfl near (i,g,j)
  rw [L.panels.off l.tuple.2.1 away,Int.zero_add] at e
  exact e

theorem static (near : Close L.sizes.N 5 v w) (g : G) : L.Linked w v g := by
  intro i j
  let u : L.V := fun _ => 0
  have q : L.signals.range u := by
    intro j
    exact sign ⟨Int.le_refl _,L.signals.pos _⟩
  have z : L.signals.enc u=0 := by
    have h := L.signals.endpoints false
    change L.signals.enc (L.signals.side false)=_
    simpa using h
  have e := L.into u L.blank_ok.range q z
    (v:=v) (w:=w) (by simpa [Form.base,Form.rest,blank] using near) (i,g,j)
  rw [show u (i,g,j)=0 from rfl,Int.zero_add] at e
  exact e

theorem permitted {h : H} (link : L.Linked w v (p.group h)) (live : L.J w h) :
    L.demand v (p.group h) (p.color h) :=
  L.panels.enlarge (x:=L.aux w) (z:=L.aux v)
    (r:=100) (d:=10) (w:=500) (by decide) (by decide)
    (fun i j => (link i j).symm) live.2.2

theorem supplies {g : G} {c : C} (link : L.Linked w v g) (hit : L.demand v g c) :
    L.offer w g c :=
  L.panels.enlarge (x:=L.aux v) (z:=L.aux w)
    (r:=500) (d:=10) (w:=1000) (by decide) (by decide) link hit

theorem ban {g : H} {cover : G → C → Prop} (link : L.Linked w v (p.group g))
    (listed : ∀ b, L.demand v (p.group g) b → cover (p.group g) b)
    (notCovered : ¬cover (p.group g) (p.color g)) :
    ¬L.J w g := fun e => notCovered (listed _ (L.permitted link e))

end Layout
end
end GSH.Ledger

