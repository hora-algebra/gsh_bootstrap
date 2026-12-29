module

public import GSH.Ordinary.Step

@[expose] public section

/-!
Assembling the numerical tiers and their divisibility chain. One
additional indicator bit occupies the lower half-step at each T.
The initial block has unit weight. Its displacement includes one bias
of its own width before the selected indicator.
-/

set_option autoImplicit false
namespace GSH.Ordinary
open High
variable {n k : Nat} {τ : Int}

structure Scale (τ : Int) (k : Nat) where
  w : Nat → Int
  pos : ∀ i, 0 < w i
  tp : 0 < τ

namespace Scale
variable (a : Scale τ k)

def init := 2*a.w 0+2

theorem initial_pos : 1≤a.init := by have := a.pos 0; unfold init;omega

noncomputable def lev : Nat → Tier
| 0 => ⟨0,0,0,0,0,0,0,0,a.init,big (a.w 0) (100*(a.init+10))⟩
| j+1 => next a.init τ k (lev j) (a.w (j+1))

theorem zero :
    (a.lev 0).M=0 ∧ (a.lev 0).R=0 ∧ (a.lev 0).W=a.init ∧
    100*(a.init+10)<(a.lev 0).L := by
  rw [lev];exact ⟨rfl,rfl,rfl,big_above (a.pos _) _⟩

theorem positive (j : Nat) : 0≤(a.lev j).M ∧ 0<(a.lev j).L := by
  induction j with
  | zero =>
    obtain ⟨m,_,_,l⟩ := a.zero
    have := a.initial_pos
    omega
  | succ j ih =>
    have t := next_ok a.initial_pos a.tp k ih.1 ih.2 (a.pos (j+1))
    have v := sizes a.initial_pos a.tp ih.1 t.toGrowth
    rw [lev]
    exact ⟨Int.le_of_lt (Int.lt_trans v.L' v.M),v.L'⟩

theorem LP (j : Nat) : 0<(a.lev j).L := (a.positive j).2

theorem step (j : Nat) : Step a.init τ k (a.lev j) (a.w (j+1)) (a.lev (j+1)) := by
  rw [lev]
  exact next_ok a.initial_pos a.tp _ (a.positive j).1 (a.LP j) (a.pos _)

theorem localBounds (j : Nat) : Sizes a.init (a.lev j) (a.lev (j+1)) :=
  sizes a.initial_pos a.tp (a.positive j).1 (a.step j).toGrowth

theorem initial_lt (j : Nat) : a.init<(a.lev (j+1)).T := by
  have := (a.positive j).1
  have := (a.localBounds j).T
  have := a.initial_pos
  omega

noncomputable def unit : Nat → Int
| 0 => 1
| j+1 => lower (a.lev (j+1))

theorem unit_pos (i : Nat) : 0<a.unit i := by
  cases i with
  | zero => exact Int.zero_lt_one
  | succ j =>
    have := (a.localBounds j).T'
    change 0<2*(a.lev (j+1)).T
    omega

theorem top_dvd (i : Nat) : a.unit i * a.w i ∣ (a.lev i).L := by
  cases i with
  | zero =>
    rw [unit,Int.one_mul,lev]
    exact big_dvd ..
  | succ j => exact (a.step j).pad

theorem through {i j : Nat} (h : i≤j) : (a.lev i).L ∣ (a.lev j).L := by
  induction h with
  | refl => exact Int.dvd_refl _
  | @step j hj ih => exact Int.dvd_trans ih (Int.dvd_trans (a.step j).link (a.step j).order)

theorem onward {i j : Nat} (h : i≤j) : a.unit i*a.w i ∣ (a.lev j).L :=
  Int.dvd_trans (a.top_dvd i) (a.through h)

theorem before {i j : Nat} (h : i≤j) : (a.lev i).L ∣ (a.lev (j+1)).T :=
  Int.dvd_trans (a.through h) (a.step j).link

theorem before_le {i j : Nat} (h : i≤j) : (a.lev i).L ≤ (a.lev (j+1)).T :=
  Int.le_of_dvd (a.localBounds j).T' (a.before h)

theorem prior {i j : Nat} (h : i<j) : a.unit i*a.w i ∣ a.unit j := by
  cases j with
  | zero => omega
  | succ j =>
    exact Int.dvd_trans (Int.dvd_trans (a.top_dvd _) (a.before (show i≤j by omega)))
      (Int.dvd_mul_left _ _)

noncomputable def total (n : Nat) := big (a.lev n).L (1000*((a.lev n).M+(a.lev n).L+1))

theorem total_size (n : Nat) : 1000*((a.lev n).M+(a.lev n).L+1)<a.total n :=
  big_above (a.LP _) _

theorem total_pos (n : Nat) : 0<a.total n := by
  have := a.positive n
  have := a.total_size n
  omega

theorem total_div (n : Nat) : (a.lev n).L ∣ a.total n := big_dvd ..

noncomputable def frame (n : Nat) : Frame n τ k where
  a := a.init
  N := a.total n
  lev := a.lev
  ap := a.initial_pos
  tp := a.tp
  init := a.zero
  growth := fun i _ => (a.step i).toGrowth
  large := a.total_size n
  div := a.total_div n

theorem early {a b : Scale τ k} {j : Nat} (h : ∀ i, i≤j → a.w i=b.w i) :
    a.init=b.init ∧ a.lev j=b.lev j := by
  have first := h 0 (Nat.zero_le _)
  have start : a.init=b.init := by rw [init,init,first]
  refine ⟨start,?_⟩
  induction j with
  | zero => rw [lev,lev,first,start]
  | succ j ih =>
    rw [lev,lev,start,ih (fun i n => h _ (by omega)),h (j+1) (by omega)]

end Scale
end GSH.Ordinary
