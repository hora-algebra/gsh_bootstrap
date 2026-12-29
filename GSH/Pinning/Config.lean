module

public import GSH.Pinning.Screen

@[expose] public section

/-!
Fix the fine labels before deciding any coarse widths. A policy
is an optional extra guard alphabet on each primary. Its inner
test may depend on the complete inner module and on its actual
tag. The finite summary of that test must be supplyable before
the inner representative is chosen.
-/
set_option autoImplicit false
namespace GSH.Pinning
open Scaled Physical Stages FineSignal Coarse
variable {E A J B C : Type} {n k m K : Nat} {τ : Int}

abbrev budget (n : Nat) := 1+4*(n+4)
abbrev Labels (E : Type) (n K : Nat) := Label (Fin n × E) (budget n) K

structure Base (E : Type) (n K m : Nat) where
  Y : Scale (Labels E n K) (Groups (budget n)) m 105
  own : ∀ l, Y.A.owner l=owner l

theorem base (h : Listed E) (n K m : Nat) (u : 0<m) : Nonempty (Base E n K m) := by
  obtain ⟨s⟩ := make owner (readyLabels ((Listed.fin n).prod h))
    (Listed.fin (2*(budget n)+3)) (m:=m) (r:=105) (L:=Labels E n K) u (by decide)
  exact ⟨⟨⟨{ s.A with owner := owner },u⟩,fun _ => rfl⟩⟩

structure Policy (n : Nat) (J B C : Type) where
  order : Part → Int
  positive : ∀ p, 0<order p
  ordinary : ∀ p, Role n → J → B → Guard (order p)
  inner : ∀ p, p.T → J → B → C → Guard (order p)
  rich : ∀ p r j b, Full (ordinary p r j b)
  complete : ∀ p j b z, Digit (order p) z →
    ∃ w : C, ∀ t, Covers (inner p t j b w) z
  dummy : C

def bare (n : Nat) (J B : Type) : Policy n J B Unit where
  order := fun _ => 1
  positive := fun _ => Int.zero_lt_one
  ordinary := fun _ _ _ _ => trivialGuard _ Int.zero_lt_one
  inner := fun _ _ _ _ _ => trivialGuard _ Int.zero_lt_one
  rich := fun _ _ _ _ => trivialFull _ _
  complete := fun _ _ _ z d => ⟨(),fun _ => trivialFull _ _ z d⟩
  dummy := ()

/-- All numbers after fine order and before the inner module.
Q₀ is the period cutoff, Φ an arbitrary joint modulus, σ a
multiple of the trial exponent. The order of the guard block
itself is not frozen until the inner module publishes p. -/
structure Config (E : Type) (n : Nat) (τ : Int) where
  K : Nat
  m : Nat
  H : Base E n K m
  d : Nat
  dp : 0<d
  Q₀ : Int
  Φ : Int
  fp : 0<Φ
  phases : ∀ q, 0<q → q≤Q₀ → q*τ∣Φ
  σ : Int
  tp : 0<τ
  sp : 0<σ
  exp : τ∣σ
  pad : Int
  pp : 0<pad
  δ : Int
  wide : 110≤δ/3
  fix : Nat
  copies : Nat
  J : Type
  B : Type
  C : Type
  before : E → J
  policy : Policy n J B C
  env : Listed E
  listedB : Listed B
  listedC : Listed C

namespace Config
variable (P : Config E n τ)
abbrev Y := P.H.Y
abbrev L := Labels E n P.K
noncomputable def D := P.Y.stride P.d
theorem pos : 0<P.D := P.Y.size P.dp
abbrev slice (q : Int) := Fin q.toNat

def ofDigit {q x : Int} (v : Digit q x) : slice q :=
  ⟨x.toNat,by unfold Digit at v;omega⟩
theorem ofDigit_val {q x : Int} (v : Digit q x) : ((ofDigit v).val:Int)=x :=
  Int.toNat_of_nonneg v.1

def residue (x : Int) : slice P.Φ :=
  ofDigit (Ordinary.rem P.fp x)

theorem residue_eq (x : Int) : ((P.residue x).val:Int)=x%P.Φ :=
  ofDigit_val _

noncomputable def seed : Seed P.σ where
  D := P.D
  pad := P.pad
  Q := fun p => P.Φ*P.policy.order p*3
  dp := P.pos
  pp := P.pp
  qp := fun p => Int.mul_pos (Int.mul_pos P.fp (P.policy.positive p)) (by decide)
  sp := P.sp

structure Form (P : Config E n τ) where
  payload : E
  plan : P.Y.Plan P.d
  tail : Bool
  phase : slice P.Φ
  parameter : P.B
  summary : P.C
  spare : Fin (P.K+1)

theorem forms : Listed P.Form := by
  apply listed_inj (P.env.prod ((P.Y.plans P.d).prod (Multiple.bools.prod
    ((Listed.fin _).prod (P.listedB.prod (P.listedC.prod (Listed.fin _)))))))
    (fun f => (f.payload,f.plan,f.tail,f.phase,f.parameter,f.summary,f.spare))
  rintro ⟨_,_,_,_,_,_,_⟩ ⟨_,_,_,_,_,_,_⟩
  simp

/-- Scalar information can be supplied on the left even if it
is only verified from the matching right summands. -/
noncomputable def modulus (k : Nat) (i : Index n) (h : History i) :=
  P.Φ*(if n+2≤i.val then ((P.seed.preview k i h).lev n).L else 1)

theorem modulus_pos (k : Nat) (i : Index n) (h : History i) :
    0<P.modulus k i h := by
  apply Int.mul_pos P.fp
  split
  · exact (P.seed.preview k i h).LP n
  · exact Int.zero_lt_one

abbrev demand (k : Nat) : Demand (n+4) :=
  fun i h => slice (P.seed.orderAt i h) × slice (P.modulus k i h)
abbrev Book (A : Type) (k : Nat) :=
  Clock P.seed A P.Form k (P.demand k) P.δ P.fix P.copies

theorem openBook (h : Listed A) (k : Nat) : Nonempty (P.Book A k) :=
  existsClock P.seed h P.forms k (P.demand k) (fun _ _ => (Listed.fin _).prod (Listed.fin _))
    (by have := P.wide;omega) P.fix P.copies

end Config
end GSH.Pinning

