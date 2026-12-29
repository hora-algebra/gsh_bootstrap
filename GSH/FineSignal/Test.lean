module

public import GSH.FineSignal.Layers

@[expose] public section

/-!
In every group at most four labels are indicated in either layer,
even for the wide test. Unequal tags of a single fine label
indicate that label in both layers. A foreign group sees the
appropriate layer unchanged on its own arm.
-/
set_option autoImplicit false
namespace GSH.FineSignal.Scheme
open Pack Signals Count
variable {L H D : Type} {r : Int}
variable (S : Scheme L H D r)

def scale (r : Int) (wide : Bool) := if wide then 2*r else r

def colors (w : Bool) : Palette L (scale r w) where
  B := S.pal.B
  pos := S.pal.pos
  mark := S.pal.mark
  digit := S.pal.digit
  sep := fun a b e => S.pal.sep a b (Multiple.loosen (by
    have := S.pos; unfold scale; split <;> omega) e)

noncomputable def ballot (w : Bool) (x : S.X) (g : H) (b : Bool) : Pattern L S.G.A.l :=
  fun i => classify (S.colors w) (x (g,b,i))

def hits (w : Bool) (x : S.X) (g : H) (b : Bool) (a : L) :=
  popular (S.ballot w x g b) a

theorem four (w : Bool) (x : S.X) (g : H) (b : Bool) :
    Mix.Small (S.hits w x g b) 4 :=
  popular_list S.all S.G.A.pos (S.ballot w x g b)

variable {S} {x y z : S.X} {g : H} {b : Bool} {a : L} {t u : S.T}

theorem enlarge (e : ∀ i, Close S.pal.B r (x (g,b,i)) (z (g,b,i)))
    (ind : S.hits false x g b a) : S.hits true z g b a := by
  apply Multiple.popular_incl _ ind
  intro j p
  have near : Close S.pal.B r (S.pal.mark a) (x (g,b,j)) :=
    Multiple.classify_hit (M:=S.colors false) p
  exact classify_eq (S.colors true) (Multiple.loosen (by unfold scale;simp;omega)
    (near.trans (e j)))

theorem primary (diff : t≠u) (eq : S.label t=S.label u)
    (l : S.left t x) (h : S.right u y)
    (e : ∀ i, Close S.pal.B r (x i+y i) (z i)) (b : Bool) :
    S.hits false z (S.group t) b (S.label t) := by
  have same : S.group t=S.group u := congrArg S.owner eq
  apply diff_implies _ (S.G.A.apart diff)
  intro i p q
  have near := e (S.group t,b,i)
  rw [primaryL l p,Int.zero_add] at near
  have f := primaryR (b:=b) h q
  rw [←same,←eq] at f
  rw [f] at near
  exact classify_eq (S.colors false) near

theorem exactL (l : S.left t x) (away : g≠S.group t) (y : S.X) (w : Bool) :
    S.hits w (valSum x y) g true=S.hits w y g true := by
  funext a
  unfold hits ballot
  simp only [valSum,foreignL l away,Int.zero_add]

theorem exactR (h : S.right t y) (away : g≠S.group t) (x : S.X) (w : Bool) :
    S.hits w (valSum x y) g false=S.hits w x g false := by
  funext a
  unfold hits ballot
  simp only [valSum,foreignR h away,Int.add_zero]

end GSH.FineSignal.Scheme
