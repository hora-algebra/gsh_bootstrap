module

public import GSH.Joining.Cost

@[expose] public section

/-! A common projected continuation starts before a bounded cost
increment. The coordinate displacement itself may be large. -/
set_option autoImplicit false
namespace GSH.Joining
open Mixed Mixed.Cold Mixed.Geom Mixed.Geom.Tape Mixed.PacketSpec Avoider Recall
open scoped Classical
noncomputable section
variable {A M V Y H E : Type} {T : Action A M V} {p : Param}
    {s : GSH.Sites.Scale} {g : RawScale} {R : Raw A g} {C : Code A M}
    {d L i j q r k z n : Nat} {F : Almanac T R s C L Y}
    {K : Dispatch.Service T p} {P : Pinning.Config E K.n K.τ}
    {S : Dispatch.Station K P} {t u : Tape A M Y g.d}
    {x y e : Int}
variable {b a : Nat}

open Mix.Period High
variable {a b a' b' i' j' n₂ : Nat} {w w' : Word A}
    {W : Control R} {o o' : Run A → Prior → Y} {P₀ : Pins W}
    {A₀ : Timeline T R s C L Y} {x₀ : A}
open Dispatch
variable {B₀ : Board K H Y g.d} {θ : Nat}
open GSH.Sites
variable {G G' : Run A} {l m r l' r' : List (Run A)}
  {v v' : Tape A M Y g.d} {p₁ p₂ : Prior} {U : Panel W w T t}

def Short (F : Almanac T R s C L Y) (t : Tape A M Y g.d)
    (j n k : Nat) : Prop :=
  (F.line t).clock s.δ (j+n) ≤ (F.line t).clock s.δ j+k*s.δ

def Common (F : Almanac T R s C L Y) (t u : Tape A M Y g.d)
    (j j' : Nat) : Prop :=
  ∃ k l r w, Short F t j k 100 ∧ Short F u j' k 100 ∧
    t=l++w ∧ u=r++w ∧ headAt l=j+k ∧ headAt r=j'+k ∧
    WellFormed (80*g.base) l ∧ WellFormed (80*g.base) r ∧ WellFormed (80*g.base) w

def Pair (F : Almanac T R s C L Y) (t u : Tape A M Y g.d)
    (j j' n k : Nat) : Prop :=
  Short F t j n k ∧ Short F u j' n k

structure Viewing (F : Almanac T R s C L Y) (t u : Tape A M Y g.d)
    (w : Word A) (a j j' : Nat) : Prop where
  wf : WellFormed L t
  wf' : WellFormed L u
  first : Reads T R w a t j
  second : Reads T R w a u j'

theorem viewing (h : TwinSuffix T W w w' a b o o' t u)
    (wf : WellFormed L t) (wf' : WellFormed L u) :
    Viewing F t u w a (W.coord w a) (W.coord w' b) := by
  refine ⟨wf,wf',fun _ => h.left.read,?_⟩
  intro i lo hi
  exact (h.observed lo).symm.trans (h.left.read lo hi)

theorem Pair.symm (h : Pair F t u j j' n k) : Pair F u t j' j n k := ⟨h.2,h.1⟩

theorem Pair.zero (F : Almanac T R s C L Y) (t u : Tape A M Y g.d) (j j' : Nat) :
    Pair F t u j j' 0 0 := by simp [Pair,Short]

theorem Pair.small (h : Pair F t u j j' i k) (le : k≤n₂) (ends : n≤i) :
    Pair F t u j j' n n₂ := by
  have := Nat.mul_le_mul_right s.δ le
  have := (F.line t).ordered s.δ (Nat.add_le_add_left ends j)
  have := (F.line u).ordered s.δ (Nat.add_le_add_left ends j')
  unfold Pair Short at *
  constructor <;> omega

theorem Pair.later (h : Pair F t u j j' i k) (ends : n≤i+5*g.d) :
    Pair F t u j j' n (k+1) := by
  have := F.space.facts
  have := F.space.large
  have := (F.line t).ending (δ:=s.δ) (b:=s.δ) (j+i) (j+n) (by omega)
  have := (F.line u).ending (δ:=s.δ) (b:=s.δ) (j'+i) (j'+n) (by omega)
  unfold Pair Short at *
  simp only [Nat.succ_mul]
  constructor <;> omega

theorem Viewing.advance (h : Viewing F t u w a j j') (yes : G.Yes R w d)
    (start : G.lo≤a+i+4*g.d) (last : a+n≤G.hi) (room : n+4*g.d≤shelter g)
    (early : Pair F t u j j' i k) :
    Pair F t u j j' n (k+43) := by
  have first := cheap (F.actual t h.wf) (h.first.span yes (k:=i+4*g.d) (by omega)
    last room F.space.align)
  have second := cheap (F.actual u h.wf') (h.second.span yes (k:=i+4*g.d) (by omega)
    last room F.space.align)
  change (F.line t).clock s.δ _≤(F.line t).clock s.δ _+42*s.δ at first
  change (F.line u).clock s.δ _≤(F.line u).clock s.δ _+42*s.δ at second
  have late := early.later (n:=i+4*g.d+1) (by have := g.positive;omega)
  unfold Pair Short at *
  simp only [Nat.add_mul,Nat.one_mul] at *
  simp only [Nat.add_assoc] at first second late
  constructor <;> omega
end
end GSH.Joining
