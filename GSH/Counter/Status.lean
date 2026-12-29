module

public import GSH.Counter.Top
public import GSH.Mixed.Geom.Control

@[expose] public section

/-!
An incidence carries its direct left and right data, if any.
Soft and hard are determined by the stage. Only the final
geometry adapter converts integer counts to naturals.
-/
set_option autoImplicit false
namespace GSH.Counter
variable {A D E H : Type} {s : Scale}
    {x y z n m a b u v t r k ξ η : Int}

open Mixed Mixed.Geom

structure Status (D E : Type) where
  left : Option D
  right : Option E

namespace Status

def blank : Status D E := ⟨none,none⟩
def kind (s : Status D E) (hard : Bool) : Kind :=
  match s.left, s.right, hard with
  | none, none, _ => .passive
  | some _, none, false => .softLeft
  | none, some _, false => .softRight
  | some _, some _, false => .softBoth
  | some _, none, true => .hardLeft
  | none, some _, true => .hardRight
  | some _, some _, true => .hardBoth

theorem sides (s : Status D E) (hard : Bool) :
    (s.kind hard).left=s.left.isSome ∧ (s.kind hard).right=s.right.isSome ∧
    ((s.kind hard).hard ↔ (s.kind hard)≠.passive ∧ hard) := by
  rcases s with ⟨_|l,_|r⟩ <;> cases hard <;> simp [kind,Kind.hard,Kind.left,Kind.right]

end Status

structure Table (s : Scale) (D E : Type) where
  decideAt : Int → Status D E
  trimAt : Int → Nat

namespace Table
variable (b : Table s D E)

abbrev openAt (n : Int) := 90≤s.stage n ∧ s.stage n≤s.Z-11

def read (n : Int) :=
  if openAt (s:=s) n then b.decideAt (n%s.period) else Status.blank

def kind (n : Int) := (b.read n).kind (decide (200≤s.stage n))

def trim (n : Int) := b.trimAt (n%s.period)

theorem stable (n : Int) : b.read n=b.read (n%s.period) := by
  simp only [read,openAt,s.stage_mod n,Int.emod_emod]

theorem kind_mod (n : Int) : b.kind n=b.kind (n%s.period) := by
  rw [kind,kind,b.stable n,s.stage_mod n]

theorem trim_mod (n : Int) : b.trim n=b.trim (n%s.period) := by
  rw [trim,trim,Int.emod_emod]

theorem stage (n : Int) (active : b.kind n≠.passive) :
    90≤s.stage n ∧ s.stage n≤s.Z-11 := by
  unfold kind read at active
  split at active
  · assumption
  · exact (active rfl).elim

theorem onset (n : Int) (nn : 0≤n) (active : b.kind n≠.passive) :
    90*s.base≤n%s.period := by
  obtain ⟨h,u⟩ := b.stage n active
  exact Int.le_trans (Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt s.basePos))
    (s.kept n nn h u).2.2

theorem hard (n : Int) (nn : 0≤n) (active : (b.kind n).hard) :
    200≤s.theta n := by
  obtain ⟨h,u⟩ := b.stage n (Kind.active active)
  have e := ((b.read n).sides _).2.2.mp active
  exact Int.le_trans (of_decide_eq_true e.2) (s.kept n nn h u).2.1

end Table
end GSH.Counter
