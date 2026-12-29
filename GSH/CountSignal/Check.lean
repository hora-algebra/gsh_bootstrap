module

public import GSH.CountSignal.Lists

@[expose] public section

/-!
Rules imposed on a pair of physical names. The two screens
are read at the nominal length. The lists are filled at that
length, but the receiver only needs to check the colors in
its own translate. A right ordinary arm has no exemption.
-/
set_option autoImplicit false
namespace GSH.CountClock
noncomputable section
open Classical Counter
variable {D E H X U : Type} {c : Nat}
    {n m u v w x y z q a b ξ η : Int}
variable {p : Plan E H X} {v₀ : Name D E H}
    {d : D} {e : E} {h : H} {j : X}

namespace Machine
variable (M : Machine p D U c)
    {t t' : M.T}
variable {M} {l l' w w' : M.Arm}
variable {g : Pitch p} {δ r g₀ s₀ a₀ p₀ c₀ ℓ χ e₀ : Int} {h' : H}

variable {s t : Screen} {i : Color} {k : Group}
    {a b : Option Group} {L : Lists}

def colorList (M : Machine p D U c) (g : Pitch p) (n : Int) : Lists :=
  choose (allocate (M.offer g n) (M.list g n))

theorem colors (e : M.offer g n k i) :
    Marked (M.colorList g n) k i :=
  choose_spec (allocate (M.offer g n) (M.list g n)) k i e

def sufficient (M : Machine p D U c) (g : Pitch p) (m : Int)
    (b : Option Group) (L : Lists) : Prop :=
  ∀ k i, b≠some k → M.seek g m k i → Marked L k i

def transport (M : Machine p D U c) (g : Pitch p) (n m : Int)
    (a : Option Group) : Prop :=
  ∀ k, a≠some k → M.link g n m k

theorem Transport.sufficient (h : M.transport g n m b) :
    M.sufficient g m b (M.colorList g n) := by
  intro k i d v
  exact colors (M.entry g (h k d) v)

theorem Placement.transport (v : M.Placement g l h p₀ a₀ e₀ c₀ ℓ χ)
    (live : p.plain (p.tag h)=false)
    (small : -p.Z≤χ-(s₀-ℓ) ∧ χ-(s₀-ℓ)≤p.Z)
    (r : Int) :
    M.transport g (r-s₀) (r-c₀) (some (p.informed (p.tag h)).1) :=
  fun _ u => v.active live small r (fun e => u (congrArg some e.symm))

theorem Placement.transparent (v : M.Placement g l h p₀ a₀ e₀ c₀ ℓ χ)
    (plain : p.plain (p.tag h)=true)
    (small : -p.Z≤a₀-(s₀-p₀) ∧ a₀-(s₀-p₀)≤p.Z)
    (r : Int) (a : Option Group) :
    M.transport g (r-s₀) (r-c₀) a :=
  fun k _ => v.ordinary plain small r k

theorem unshifted (M : Machine p D U c) (g : Pitch p) (cut : c₀=p₀+a₀)
    (small : -p.Z≤a₀-(s₀-p₀) ∧ a₀-(s₀-p₀)≤p.Z)
    (r : Int) (a : Option Group) :
    M.transport g (r-s₀) (r-c₀) a :=
  fun k _ => M.static g (z:=0) (p₀:=p₀) (a₀:=a₀) (e₀:=0) (by omega)
    (by simp) (by have := length g;have := p.bottom.xn;omega) k

theorem excluded (e : M.transport g n m s.src) (v : M.sufficient g m s.tgt s.marks)
    (candidate : M.signal g n j) :
    ¬s.permits (p.informed j).1 (p.informed j).2 := by
  intro y
  have z := M.caught g candidate (e _ (fun a => y.1 (.inl a)))
  exact y.2 (v _ _ (fun b => y.1 (.inr b)) z)

theorem fine_excluded (e : M.transport g n m none) (v : M.sufficient g m none L)
    (candidate : M.signal g n j) :
    ¬(Screen.fine L).permits (p.informed j).1 (p.informed j).2 :=
  excluded e v candidate

end Machine
end
end GSH.CountClock

