module

public import GSH.LowPulse.Pick

@[expose] public section

/-!
The supplementary mask is repeated in sixteen panels.
A request may prescribe a zero-left panel for each of three
independent witness positions. Every unequal tag pair still
signals on at least thirteen panels. Since at most four colors
occur on each panel, at most four pass the combined test.
-/
set_option autoImplicit false
namespace GSH.LowPulse
open Signals Pack Count
variable {k c : Nat} {δ : Int} {E : Fin 2 → Type} {D : Stages.Demand 2}
    {a : Ready E D δ k c} {H G C : Type} {p : Keys a H G C}

abbrev Panel := Fin 16
abbrev Locks := Fin 3 → Panel

structure Layer (p : Keys a H G C) where
  locks : a.T → Locks

noncomputable section
open Classical
namespace Layer
variable (b : Layer p)
abbrev J (_ : Layer p) := Panel × p.I
abbrev V (b : Layer p) := Vec b.J
def blocked (t : a.T) (i : Panel) := ∃ j, b.locks t j=i
def row (_ : Layer p) (x : Panel × p.I → Int) (i : Panel) : p.X := fun j => x (i,j)
def pair (t : a.T) (i : b.J) : Sides p.pal.B :=
  if b.blocked t i.1 then Sides.left p.zero else p.slot t i.2
def L (t : a.T) (x : b.V) := ∀ i, (b.pair t i).L (x i)
def R (t : a.T) (y : b.V) := ∀ i, (b.pair t i).R (y i)

theorem listed : Listed b.J := (Listed.fin _).prod p.listed

theorem full (t : a.T) (z : b.V) (ok : ∀ i, Digit p.pal.B (z i)) :
    ∃ x y, b.L t x ∧ b.R t y ∧ valSum x y=z := by
  have all (i : b.J) := (b.pair t i).full (ok i)
  exact ⟨fun i => (all i).choose,fun i => (all i).choose_spec.choose,
    fun i => (all i).choose_spec.choose_spec.1,
    fun i => (all i).choose_spec.choose_spec.2.1,
    funext fun i => (all i).choose_spec.choose_spec.2.2⟩

variable {x y z : b.V} {t u : a.T} {g : G} {i : Panel}

theorem lock (h : b.L t x) (l : b.blocked t i) (j : p.I) : x (i,j)=0 := by
  have e := h (i,j)
  simp only [pair,l,↓reduceIte] at e
  exact e

theorem restL (h : b.L t x) (l : ¬b.blocked t i) : p.left t (b.row x i) := by
  intro j
  have e := h (i,j)
  simp only [pair,l,↓reduceIte] at e
  exact e

theorem restR (h : b.R t y) (l : ¬b.blocked t i) : p.right t (b.row y i) := by
  intro j
  have e := h (i,j)
  simp only [pair,l,↓reduceIte] at e
  exact e

theorem off (h : b.L t x) (away : ∀ v, p.role t=some v → g≠p.group v)
    (i : Panel) (j : a.Z) : x (i,g,j)=0 := by
  by_cases e : b.blocked t i
  · exact b.lock h e _
  · exact p.off (b.restL h e) away j

def mask (x : b.V) (g : G) (v : C) (r : Int) :=
  13≤Mix.hits (List.finRange 16) (fun i => p.hit (b.row x i) g v r)

theorem four (x : b.V) (g : G) (r : Int) (h : r≤2000) :
    Mix.Small (fun v => b.mask x g v r) 4 := by
  apply Mix.Small.density (d:=4) (k:=13) (s:=16) (List.finRange 16) (by simp)
    (fun v i => p.hit (b.row x i) g v r)
  · exact fun i _ => p.hit_four _ _ _ h
  · intro v k
    rw [List.length_finRange]
    unfold mask at k
    omega
  · decide

theorem enlarge {r d w : Int} {v : C} (k : r+d≤w) (cap : w≤2000)
    (near : ∀ i j, Close p.pal.B d (x (i,g,j)) (z (i,g,j))) (hit : b.mask x g v r) :
    b.mask z g v w :=
  Nat.le_trans hit (Mix.hits_mono (fun i _ h => p.enlarge k cap (near i) h))

end Layer
end
end GSH.LowPulse

