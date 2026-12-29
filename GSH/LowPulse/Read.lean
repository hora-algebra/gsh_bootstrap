module

public import GSH.LowPulse.Groups
public import GSH.Multiple.Both

@[expose] public section

/-!
The only use of foreign supplementary masks is through
one-sided readings. The true group is entirely ignored on
matching informed offers.
-/
set_option autoImplicit false
namespace GSH.LowPulse.Keys
open Signals Pack Count
variable {k c : Nat} {δ : Int} {E : Fin 2 → Type} {D : Stages.Demand 2}
    {a : Ready E D δ k c} {H G C : Type} (p : Keys a H G C)
    {x y z : p.X} {t u : a.T} {h : H} {g : G}
noncomputable section
open Classical

theorem off (l : p.left t x) (away : ∀ b, p.role t=some b → g≠p.group b)
    (j : a.Z) : x (g,j)=0 := by
  have b := l (g,j)
  cases e : p.role t with
  | none => simp only [slot,e] at b; exact b
  | some v => simp only [slot,e,away v e,false_and,↓reduceIte] at b;exact b

theorem zerobit (l : p.left t x) (role : p.role t=some h)
    {j : a.Z} (zero : p.orient t j=false) : x (p.group h,j)=0 := by
  have b := l (p.group h,j)
  simp only [slot,role,zero,Bool.false_eq_true,and_false,↓reduceIte] at b
  exact b

theorem onebit (r : p.right t y) (role : p.role t=some h)
    {j : a.Z} (one : p.orient t j=true) :
    y (p.group h,j)=p.pal.mark (p.color h) := by
  have b := r (p.group h,j)
  simp only [slot,role,one,and_self,↓reduceIte] at b
  exact b

def narrow (r : Int) (budget : r≤2000) : Palette C r where
  B := p.pal.B
  pos := p.pal.pos
  mark := p.pal.mark
  digit := p.pal.digit
  sep := fun i j e => p.pal.sep i j (Multiple.loosen (by omega) e)

def ballot (x : p.X) (g : G) (r : Int) (b : r≤2000) :=
  fun i => classify (p.narrow r b) (x (g,i))

def hit (x : p.X) (g : G) (v : C) (r : Int) :=
  ∃ b : r≤2000, popular (p.ballot x g r b) v

theorem hit_four (x : p.X) (g : G) (r : Int) (b : r≤2000) :
    Mix.Small (fun v => p.hit x g v r) 4 :=
  Mix.Small.implies (popular_list p.all (a.watches 0).pos (p.ballot x g r b))
    (fun _ h => by rcases h with ⟨_,u⟩; exact u)

end
end GSH.LowPulse.Keys

