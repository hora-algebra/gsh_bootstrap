module

public import GSH.Language

@[expose] public section

/-!
Interface from Chapters 3–5 to Chapter 6. Relative windows contain
literal letters only. An unknown supplementary tag is existentially
hidden in each unilateral test. Agreement is required to synchronize
all common fields, not any data extraneous to this claim.
-/
set_option autoImplicit false
namespace GSH.Avoider

structure Action (α M V : Type) where
  prod : Word α → M
  unit : M
  mul : M → M → M
  zero : V
  plus : V → V → V
  act : V → M → V
  nil : prod [] = unit
  append : ∀ x y, prod (x++y) = mul (prod x) (prod y)
  id : ∀ x, act x unit=x
  action : ∀ x s t, act (act x s) t = act x (mul s t)
  distrib : ∀ x y s, act (plus x y) s=plus (act x s) (act y s)
  origin : ∀ x, plus x zero=x
  assoc : ∀ x y z, plus (plus x y) z=plus x (plus y z)

abbrev Color := Fin 14401
abbrev Forecast := Fin 120 → Option Color
abbrev History := Fin 120 → Forecast
abbrev Rank := Fin 4000000000000

structure Packet where
  bit : Bool
  index : Fin 10
  rank : Rank
  give : History

structure Command where
  u : Color
  W : Forecast
  packet : Packet

structure Prior (M V : Type) where
  remaining : Fin 109
  packet : Packet
  W : Forecast
  b : M → V

structure Claim (M V : Type) where
  want : Command
  x : V
  y : V
  seen : History
  past : Option (Prior M V)

/-- For the actual tuple, prefixProduct is g[p,h) and beta m
is β_p evaluated at the true last letter with product extended
by m. False tuples use their putative products. -/
structure Signal (M V : Type) where
  cmd : Command
  prefixProduct : M
  beta : M → V

structure Scale where
  H : Nat
  g : Nat
  gap : Nat
  positive : 0<H
  width : 1000*H<g
  enough : 100* (1000000*g)<gap

def Scale.R (d : Scale) := 1000000*d.g
def Scale.G (d : Scale) := 1000000*d.R
def Scale.L (d : Scale) := 10000000000010000*d.gap

variable {α M V : Type}

def part (w : Word α) (p q : Nat) := (w.drop p).take (q-p)

def Direct (T : Action α M V) (l r : Claim M V) (s : Signal M V) :=
  s.cmd = ⟨l.want.u,r.want.W,r.want.packet⟩ ∧
  ∀ m, T.plus (T.act l.x (T.mul s.prefixProduct m)) (s.beta m)=r.y

/-- The site function sees the last R letters, truncated on the
left at a true beginning. delay and output see a suffix with the
first letter at the site, truncated on the right at 3M₀.
An offset passed on the right is θ+H−c. -/
structure Reader (α M V : Type) where
  past : Word α → Prop
  delay : Word α → Nat
  output : Word α → Signal M V
  left : Word α → Claim M V → Prop
  right : Word α → Claim M V → Nat → (Signal M V → Prop) → Prop

namespace Reader
variable (D : Reader α M V) (d : Scale)

def site (w : Word α) (p : Nat) :=
  p ≤ w.length ∧ D.past ((w.take p).drop (p-d.R))

def theta (w : Word α) (p : Nat) := p+D.delay ((w.drop p).take (3*d.gap))
def sig (w : Word α) (p : Nat) := D.output ((w.drop p).take (3*d.gap))
def stop (w : Word α) (p : Nat) := D.theta d w p+2*d.H
def arm (w : Word α) (c : Nat) (h : Claim M V) (z : Nat) (s : Signal M V → Prop) :=
  D.right ((w.drop c).take (3*d.gap)) h z s
end Reader

/-- All data in the trial alphabet are fixed before choosing g or
the exponent. The gap bound and the functions on bounded windows
may depend on the exponent. Nothing here states a property of
controller trajectories or of legal factorizations. -/
structure Inputs (A : Lang α) (T : Action α M V) (d : Scale) (D : Reader α M V) : Prop where
  spaced : ∀ w, A w → ∀ p q, D.site d w p → D.site d w q → p<q → p+d.g≤q
  dense : ∀ w, A w → ∀ i, i+d.gap≤w.length →
    ∃ p, D.site d w p ∧ i≤p ∧ p≤i+d.gap
  bound : ∀ w, D.delay w ≤ d.H
  settled : ∀ w, A w → ∀ p q, D.site d w p → D.site d w q → p<q →
    p+4*d.gap≤w.length →
    D.theta d w p=D.theta d (w.take q) p ∧ D.sig d w p=D.sig d (w.take q) p
  product : ∀ w, A w → ∀ p, D.site d w p → p+4*d.gap≤w.length →
    (D.sig d w p).prefixProduct=T.prod (part w p (D.stop d w p))
  contact : ∀ w, A w → ∀ p, D.site d w p → p+4*d.gap≤w.length →
    ∀ c, p≤c → c≤p+d.H → ∀ l r z S,
      D.left (part w p c) l → D.arm d w c r z S →
      Direct T l r (D.sig d w p) ∨
      l=r ∧ c+z=D.theta d w p+d.H ∧ S (D.sig d w p)
  supply : ∀ w, A w → ∀ p, D.site d w p → p+4*d.gap≤w.length →
    ∀ h, ∃ c z S, p≤c ∧ c≤p+d.H ∧ D.left (part w p c) h ∧
      D.arm d w c h z S ∧ c+z=D.theta d w p+d.H ∧
      S (D.sig d w p) ∧ ∀ s, S s → s=D.sig d w p ∨ Direct T h h s

end GSH.Avoider
