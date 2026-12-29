module

public import GSH.FineSignal.Supply

@[expose] public section

/-!
Pass from the fine scale to a physical stride. In an active
plan the coarse tag fixes the high part of the left remainder.
On a passive plan it fixes both the left remainder and the total.
The right checks ordinariness universally over compatible left
remainders. On a prescribed sum this costs no choices.
-/
set_option autoImplicit false
namespace GSH.FineSignal.Scale
open Ordinary Pack
variable {L H : Type} {r : Int} {m d : Nat}
variable (S : Scale L H m r)
noncomputable def stride (d : Nat) := S.N*(d:Int)
abbrev Ph (d : Nat) := Fin (S.stride d).toNat
abbrev Plan (d : Nat) := (L × S.Pin × Fin d) ⊕ (S.Ph d × S.Ph d)

theorem plans (d : Nat) : Listed (S.Plan d) :=
  (S.A.all.prod ((Listed.fin _).prod (Listed.fin _))).sumType
    ((Listed.fin _).prod (Listed.fin _))

theorem size (p : 0<d) : 0<S.stride d := Int.mul_pos S.np (by omega)
theorem factor (d : Nat) : S.N∣S.stride d := Int.dvd_mul_right ..

noncomputable def view (p : S.Plan d) : S.View :=
  match p with
  | .inl (l,k,_) => .inl (l,k)
  | .inr (i,j) => .inr (S.pin i.val,S.pin ((j.val:Int)-i.val))

def preL (p : S.Plan d) (e : Option S.T) (a : Int) : Prop :=
  Digit (S.stride d) a ∧ S.Left (S.view p) e a ∧
  match p with
  | .inl (_,_,i) => a/S.N=i.val
  | .inr (i,_) => a=i.val

def preR (p : S.Plan d) (e : Option S.T) (b : Int) : Prop :=
  Signed (S.stride d) b ∧ S.Right (S.view p) e b ∧
  (∀ a, S.preL p e a → Digit (S.stride d) (a+b)) ∧
  match p with
  | .inl _ => True
  | .inr (i,j) => b=(j.val:Int)-i.val

theorem concrete (i : S.Ph d) : Digit (S.stride d) (i.val:Int) := by
  have := i.isLt
  unfold Digit
  omega

def index {z : Int} (h : Digit (S.stride d) z) : S.Ph d :=
  ⟨z.toNat,by unfold Digit at h;omega⟩

theorem indexed {z : Int} (h : Digit (S.stride d) z) :
    ((S.index h).val:Int)=z := Int.toNat_of_nonneg h.1

variable {S} {p : S.Plan d} {e e' : Option S.T} {a b z : Int}

theorem ordinary (l : S.preL p e a) (h : S.preR p e b) :
    Digit (S.stride d) (a+b) ∧
    ∀ k, S.signal (a+b) k ↔ S.proposed (S.view p) k :=
  ⟨h.2.2.1 a l,verified l.2.1 h.2.1⟩

theorem fixed {i j : S.Ph d} (l : S.preL (.inr (i,j)) e a)
    (h : S.preR (.inr (i,j)) e' b) :
    e=none ∧ e'=none ∧ a=i.val ∧ b=(j.val:Int)-i.val := by
  cases e <;> cases e'
  · exact ⟨rfl,rfl,l.2.2,h.2.2.2⟩
  · exact False.elim h.2.1
  · exact False.elim l.2.1
  · exact False.elim l.2.1

theorem passivePlan (ha : Digit (S.stride d) a) (hz : Digit (S.stride d) z) :
    let p : S.Plan d := .inr (S.index ha,S.index hz)
    S.preL p none a ∧ S.preR p none (z-a) := by
  dsimp only [preL,preR,view,Left,Right]
  rw [S.indexed ha,S.indexed hz]
  refine ⟨⟨ha,rfl,rfl⟩,?_,rfl,?_,rfl⟩
  · unfold Digit at ha hz;unfold Signed;omega
  · intro x h
    have ea : x=a := h.2.2
    rwa [ea,Int.add_comm,Int.sub_add_cancel]

end GSH.FineSignal.Scale
