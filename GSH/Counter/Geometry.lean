module

public import GSH.Counter.Status

@[expose] public section

/-!
Realization of the top and status fields used by the raw
erasure and support chart. The hard predicate is existential
in the raw template and is unique whenever it is consulted.
-/
set_option autoImplicit false
namespace GSH.Counter
variable {A D E H : Type} {s : Scale}
    {x y z n m a b u v t r k ξ η : Int}

open Mixed Mixed.Geom
variable {g : RawScale} {h : Table s D E}

structure Fits (s : Scale) (g : RawScale) : Prop where
  base : (g.base:Int)=s.base
  turns : (g.turns:Int)=s.Z

namespace Fits
variable (u : Fits s g)

theorem period (u : Fits s g) : (g.period:Int)=s.period := by
  unfold RawScale.period
  rw [Int.natCast_mul,u.base,u.turns];rfl

theorem lower (u : Fits s g) (n : Nat) :
    (s.theta n).toNat*g.base≤n := by
  by_cases a : 0≤s.theta n
  · apply Int.ofNat_le.mp
    rw [Int.natCast_mul,Int.toNat_of_nonneg a,u.base]
    exact (s.bounds n).1
  rw [Int.toNat_of_nonpos (by omega),Nat.zero_mul]
  omega

theorem upper (u : Fits s g) (n : Nat) :
    n<((s.theta n).toNat+2)*g.base := by
  apply Int.ofNat_lt.mp
  rw [Int.natCast_mul,Int.natCast_add,u.base]
  exact Int.lt_of_lt_of_le (s.bounds n).2
    (Int.mul_le_mul_of_nonneg_right (by omega) (Int.le_of_lt s.basePos))

theorem many (u : Fits s g) : 10000≤g.turns := by
  have := u.turns
  have := s.zp
  omega

def plain (u : Fits s g) (a : A) (phase : Nat → High.Line A → Nat) : Raw A g where
  letter := a
  positive := by have := u.many;omega
  top := fun n => (s.theta n).toNat
  lower := u.lower
  upper := u.upper
  phase := phase
  hard := fun _ _ _ => False

def raw (u : Fits s g) (a : A) (phase : Nat → High.Line A → Nat)
    (b : Table s D E) : Raw A g :=
  let p := u.plain a phase
  { p with hard := fun w l r =>
    ∃ q f, p.Support w l r q f ∧ (b.kind (p.count f q l r)).hard }

theorem hard (u : Fits s g) {b : Table s D E} {a : A} {phase : Nat → High.Line A → Nat}
    {w : Word A} {l r q : Nat} {f : High.Line A}
    (h : (u.raw a phase b).Support w l r q f)
    (large : 200≤(u.raw a phase b).top ((u.raw a phase b).count f q l r)) :
    (u.raw a phase b).hard w l r ↔ (b.kind ((u.raw a phase b).count f q l r)).hard := by
  let t := u.raw a phase b
  change 200≤t.top (t.count f q l r) at large
  have a₀ : 2*g.d≤t.count f q l r := by
    have lo := t.lower (t.count f q l r)
    have hi := Nat.mul_le_mul_right g.base large
    have := g.thick
    omega
  have c := Nat.le_mul_of_pos_right (t.count f q l r) h.positive
  have h₀ := h.offset
  have len := (h.retained large).1
  constructor
  · rintro ⟨q',f',h',val⟩
    have both : (u.plain a phase).Support w l r q f :=
      ⟨h.left,h.right,h.small,h.primitive,h.letters,h.begins,h.ends⟩
    obtain ⟨eq,rfl,_⟩ := both.unique h' (by
      change _+t.count f q l r*q≤r at len
      omega)
    subst f'
    exact val
  · intro v
    exact ⟨q,f,⟨h.left,h.right,h.small,h.primitive,h.letters,h.begins,h.ends⟩,v⟩

end Fits
end GSH.Counter
