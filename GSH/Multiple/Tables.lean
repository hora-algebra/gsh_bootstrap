module

public import GSH.Stages.Finite

@[expose] public section

/-!
Several tables on the same bit word. A single use of GSH.Count.codebook
suffices. A vector of pattern entries may be encoded as one alphabet
letter, and a requested column occupies another letter. Column counts
for the unused letters may be set to zero.
-/

set_option autoImplicit false
namespace GSH.Multiple
open Count Count.Size Signals Stages
variable {P C A W : Type} {l k : Nat}

abbrev Field (P C : Type) := (P × C) ⊕ (P → Option C)
abbrev Multi (P C : Type) (l : Nat) := P → Pattern C l
abbrev PropField (P C W : Type) := (P × C) ⊕ W

def encode (u : Multi P C l) : Pattern (Field P C) l :=
  fun j => some (.inr (fun r => u r j))

def decode (v : Pattern (Field P C) l) : Multi P C l :=
  fun r j => match v j with
  | some (.inr f) => f r
  | _ => none

noncomputable def tables (v : Pattern (Field P C) l) (x : Bits l) :
    Table (Field P C) l
| .inl (r,a) => want (decode v r) x a
| .inr _ => 0

theorem field (hp : Listed P) (hc : Listed C) : Listed (Field P C) :=
  (hp.prod hc).sumType (listed_pi hp (fun _ => hc.opt))

structure Many (P C W A : Type) (k : Nat) where
  T : Type
  listed : Listed T
  l : Nat
  pos : 0 < l
  data : T → A
  prop : T → P → PropList C l
  extra : T → PropList W l
  bits : T → Bits l
  count : T → P → Table C l
  apart : ∀ {t u}, t ≠ u → 2*l ≤ 9*diff (bits t) (bits u)
  cover : ∀ (a : A) (g : P → PropList C l) (e : PropList W l)
    (p : Multi P C l) (js : List (Fin l)), js.length ≤ k →
    ∃ t, data t=a ∧ prop t=g ∧ extra t=e ∧
      (∀ r, count t r=want (p r) (bits t)) ∧ (∀ j ∈ js, bits t j=false)

theorem many (hp : Listed P) (hc : Listed C) (hw : Listed W) (ha : Listed A)
    (k : Nat) : Nonempty (Many P C W A k) := by
  obtain ⟨cl,ec⟩ := field hp hc
  obtain ⟨pl,ep⟩ := (hp.prod hc).sumType hw
  obtain ⟨as,ea⟩ := ha
  let s := 2*pl.length+k+cl.length
  let h := as.length
  let L := len (rep s h)
  have lp : 0 < L := len_pos (rep_pos _ _)
  obtain ⟨fl,fn,ef,fℓ⟩ := field_list ep ea L
  have size : fl.length ≤ 2^h*(L+1)^s := by
    have a : as.length ≤ 2^h := Nat.le_of_lt (Nat.lt_pow_self (by decide))
    have b : L+2 ≤ (L+1)^2 := by
      rw [Nat.pow_two]
      have e := Nat.mul_le_mul_right (L+1) (show 2 ≤ L+1 by omega)
      omega
    have c := Nat.pow_le_pow_left b pl.length
    rw [← Nat.pow_mul] at c
    exact Nat.le_trans fℓ (Nat.mul_le_mul a (Nat.le_trans c
      (Nat.pow_le_pow_right (by omega) (by unfold s; omega))))
  obtain ⟨book⟩ := codebook (s:=s) (h:=h) (k:=k) ec ef fn
    (by unfold s; omega) (by unfold s; omega) size tables
  let T := Slot (A × PropList (PropField P C W) L) L cl.length k
  have hf : Listed T := Listed.prod ⟨fl,ef⟩ (Listed.fin _)
  refine ⟨T,hf,L,lp,fun t => t.1.1,fun t p a => t.1.2 (.inl (p,a)),
    fun t w => t.1.2 (.inr w),fun t => (book.val t).1,
    fun t p a => (book.val t).2 (.inl (p,a)),
    fun {t u} => book.apart t u,?_⟩
  intro a g e p js hjs
  let q : PropList (PropField P C W) L := fun x => match x with
    | .inl (r,i) => g r i
    | .inr w => e w
  obtain ⟨i,hi,ht⟩ := book.cover (a,q) (encode p) js hjs
  refine ⟨((a,q),i),rfl,rfl,rfl,?_,hi⟩
  intro r
  funext b
  exact congrFun ht (.inl (r,b))

def Many.atIndex (B : Many P C W A k) (p : P) : Tags C A k where
  T := B.T
  listed := B.listed
  l := B.l
  pos := B.pos
  data := B.data
  prop := fun t => B.prop t p
  bits := B.bits
  table := fun t => B.count t p
  apart := B.apart
  cover := by
    intro a g v js hjs
    obtain ⟨t,b,c,_,d,f⟩ := B.cover a (fun _ => g) (fun _ => none) (fun _ => v) js hjs
    exact ⟨t,b,congrFun c p,d p,f⟩

end GSH.Multiple
