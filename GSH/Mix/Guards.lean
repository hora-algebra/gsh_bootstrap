module

public import GSH.Mix.Shift
public import GSH.Mix.Rounding
public import GSH.Mix.Addresses

@[expose] public section

/-!
Terminal guard tests. This file covers the deterministic implications
from digit estimates to the projected right, rejection of earlier
mismatches, and the cost of the tests on agreement. The address sparsity
property in §16.2 is stated explicitly as a premise in the cost bound.
-/

set_option autoImplicit false
namespace GSH.Mix.Guards
open GSH.Mix.Carry

variable {A I P : Type}
  {M Q R r u v x y z : Int}

def NearSet (M r : Int) (V : Int → Prop) (z : Int) : Prop :=
  ∃ v, V v ∧ Close M z v r

theorem separate (pos : 0<R) (space : 100*R < M)
    (budget : r ≤ R) (zero : Close M z 0 r) (high : Close M z (20*R) r) :
    False := by
  obtain ⟨k,lo,hi⟩ := high.symm.trans zero
  by_cases kp : 0 ≤ k
  · have := Int.mul_nonneg kp (show 0 ≤ M by omega)
    omega
  · have := Int.mul_le_mul_of_nonneg_right (show k ≤ -1 by omega)
      (show 0 ≤ M by omega)
    rw [Int.neg_mul,Int.one_mul] at this
    omega

/-- This index set may consist solely of the projections needed by
the direct action. No disagreement row or auxiliary data occur here. -/
theorem projection_unique (req : P → I → Option Int) (reading : I → Int)
    (pos : 0<R) (space : 100*R<M) (budget : r≤R)
    (pair : ∀ u v, u≠v → ∃ i, (req u i=some 0 ∧ req v i=some (20*R)) ∨
       (req v i=some 0 ∧ req u i=some (20*R)))
    (p q : P)
    (hp : ∀ i a, req p i=some a → Close M (reading i) a r)
    (hq : ∀ i a, req q i=some a → Close M (reading i) a r) :
    p=q := by
  by_cases same : p=q
  · exact same
  obtain ⟨i,options⟩ := pair p q same
  rcases options with ⟨zero,high⟩ | ⟨zero,high⟩
  · exact False.elim (separate pos space budget (hp i _ zero) (hq i _ high))
  · exact False.elim (separate pos space budget (hq i _ zero) (hp i _ high))

def Difference (V U : Int → Prop) (w : Int) :=
  ∃ v u, V v ∧ U u ∧ w=v-u

abbrev Vec (I : Type) := I → Int

structure Array (A I : Type) where
  order : Int
  radius : Int
  U : Int → Prop
  V : Int → Prop
  inner : A → Prop
  name : A → Vec I

namespace Array
variable (f : Array A I) {h : A} {g b d x Z : Vec I}

def inV (z : Vec I) : Prop :=
  ∀ i, NearSet f.order f.radius f.V (z i)

def inD (z : Vec I) : Prop :=
  ∀ i, NearSet f.order f.radius (Difference f.V f.U) (z i)

def reject (h : A) (z : Vec I) : Prop :=
  f.inD z ∨ f.inV z ∨
  ∃ a, f.inner a ∧ a ≠ h ∧ f.inV (fun i => z i + f.name a i)

def sparseSet (Z : Vec I) (h : A) : Prop :=
  f.inV (fun i => Z i - f.name h i) ∨
  f.inD (fun i => Z i - f.name h i) ∨
  ∃ a, f.inner a ∧ a ≠ h ∧
     f.inV (fun i => Z i - f.name h i + f.name a i)

def sparse (k : Nat) : Prop := ∀ Z, Small (f.sparseSet Z) k

def alternatives (h : A) (x : Vec I) : Prop :=
  (∀ i, f.U (x i)) ∨ (∀ i, x i=0) ∨
    ∃ a, f.inner a ∧ a≠h ∧ ∀ i, x i=f.name a i

/-- A successful foreign comparison on a true earlier mismatch
always forces one of the three receiver vetoes. -/
theorem rejects_foreign (earlier : f.alternatives h x)
    (available : Q+r ≤ f.radius)
    (movesRaw : ∀ i, Close f.order (g i) (x i+(b i+d i)) Q)
    (foreign : ∀ i, NearSet f.order r f.V (g i)) :
    f.reject h (fun i => b i+d i) := by
  have moves : ∀ i, NearSet f.order f.radius f.V (x i+(b i+d i)) := by
    intro i
    obtain ⟨v,hv,near⟩ := foreign i
    exact ⟨v,hv,((movesRaw i).symm.trans near).mono available⟩
  rcases earlier with ordinary | positive | ⟨a,inner,diff,atAddress⟩
  · left
    intro i
    obtain ⟨v,hv,k,lo,hi⟩ := moves i
    change NearSet f.order f.radius (Difference f.V f.U) (b i+d i)
    exact ⟨v-x i,⟨v,x i,hv,ordinary i,rfl⟩,⟨k,by omega,by omega⟩⟩
  · right
    left
    intro i
    have p := moves i
    rwa [positive i,Int.zero_add] at p
  · refine Or.inr (Or.inr ⟨a,inner,diff,?_⟩)
    intro i
    have p := moves i
    rwa [atAddress i,Int.add_comm] at p

/-- Agreement converts a veto into the sparse bad set, with the
whole target vector independent of the chosen tag. -/
theorem lost (target : ∀ i, b i=Z i-f.name h i)
    (veto : f.reject h b) : f.sparseSet Z h := by
  have eq : b = (fun i => Z i - f.name h i) := funext target
  rw [eq] at veto
  rcases veto with v | v | v
  · exact Or.inr (Or.inl v)
  · exact Or.inl v
  · exact Or.inr (Or.inr v)

theorem cost {k : Nat} {centers : Vec I → Prop} (small : f.sparse k)
    (bound : Small centers 2) :
    Small (fun h => ∃ Z b, centers Z ∧ (∀ i, b i=Z i-f.name h i) ∧ f.reject h b)
      (2*k) := by
  apply (bound.bind (r := f.sparseSet) (fun Z _ => small Z)).implies
  rintro h ⟨Z,b,hz,eq,veto⟩
  exact ⟨Z,hz,f.lost eq veto⟩
end Array


theorem native_zero (calculation : Close M z (0+(x+y)) Q)
    (tested : Close M z 0 r) (available : Q+r≤R) :
    Close M (x+y) 0 R := by
  rw [Int.zero_add] at calculation
  exact (calculation.symm.trans tested).mono available

def phase (R : Int) (i : Nat) : Int := (i+1 : Nat)*(20*R)

theorem phaseBounds (p : 0<R) {i : Nat} (hi : i<20) :
    20*R ≤ phase R i ∧ phase R i ≤ 400*R := by
  have lb : 1 ≤ ((i+1 : Nat) : Int) := by omega
  have ub : ((i+1 : Nat) : Int) ≤ 20 := by omega
  have nn : 0≤20*R := by omega
  have lo := Int.mul_le_mul_of_nonneg_right lb nn
  have up := Int.mul_le_mul_of_nonneg_right ub nn
  rw [Int.one_mul] at lo
  unfold phase
  omega

theorem phaseGap (p : 0<R) {i j : Nat} (lt : i<j) :
    phase R i+20*R ≤ phase R j := by
  have cmp : ((i+1 : Nat) : Int)+1 ≤ ((j+1 : Nat) : Int) := by omega
  have move := Int.mul_le_mul_of_nonneg_right cmp (show 0≤20*R by omega)
  rw [Int.add_mul,Int.one_mul] at move
  exact move

theorem phase_unique (p : 0<R) (space : 1000*R < M)
    {i j : Nat} (ib : i<20) (jb : j<20)
    (near : Close M (phase R i) (phase R j) (R+R)) :
    i=j := by
  have lo := phaseBounds p ib
  have hi := phaseBounds p jb
  obtain ⟨k,l,u⟩ := near
  have kz : k=0 := by
    by_cases kp : 0 < k
    · have cmp := Int.mul_le_mul_of_nonneg_right (show 1≤k by omega)
        (show 0 ≤ M by omega)
      rw [Int.one_mul] at cmp
      omega
    by_cases km : k < 0
    · have cmp := Int.mul_le_mul_of_nonneg_right (show k≤ -1 by omega)
        (show 0 ≤ M by omega)
      rw [Int.neg_mul,Int.one_mul] at cmp
      omega
    · omega
  rw [kz,Int.zero_mul] at l u
  by_cases lt : i<j
  · have := phaseGap p lt
    omega
  by_cases gt : j<i
  · have := phaseGap p gt
    omega
  · omega

theorem phase_cost (p : 0<R) (space : 1000*R < M)
    {centers : Int → Prop} (small : Small centers 2) :
    Small (fun i => ∃ z, centers z ∧ i<20 ∧ Close M (z-phase R i) 0 R) 2 := by
  have one : ∀ z, centers z → Small
       (fun i => i<20 ∧ Close M (z-phase R i) 0 R) 1 := by
    intro z _
    apply Small.unique
    rintro i j ⟨ib,a⟩ ⟨jb,b⟩
    apply phase_unique p space ib jb
    obtain ⟨k,lo,hi⟩ := b.via a
    exact ⟨k,by omega,by omega⟩
  exact small.bind (r := fun z i => i<20 ∧ Close M (z-phase R i) 0 R) one

theorem phase_available (p : 0<R) (space : 1000*R < M)
    {centers : Int → Prop} (small : Small centers 2) :
    ∃ i, i<20 ∧ ∀ z, centers z → ¬Close M (z-phase R i) 0 R := by
  obtain ⟨i,mem,avoid⟩ := (phase_cost p space small).avoid
    (List.nodup_range (n := 20)) (by simp)
  have bound := List.mem_range.mp mem
  exact ⟨i,bound,fun z hz bad => avoid ⟨z,hz,bound,bad⟩⟩

open GSH.Mix.Addresses

/-- No foreign private digits are imposed on a candidate. Only its
current displacement is read. The same concrete tag is free to have other
realizations of other displacements. -/
structure Proposal (book : Book A) (privateModulus : A → Int)
    (t : Int) (x : A) (displacement : Int) : Prop where
  global : Close book.order t (book.addr x) 0
  localRead : t % privateModulus x = displacement

/-- Every actual positive left must also clear the foreign digits. -/
structure Lift (book : Book A) (privateModulus : A → Int)
    (t : Int) (x : A) (displacement : Int) : Prop extends
      Proposal book privateModulus t x displacement where
  foreign : ∀ y, y ≠ x → t % privateModulus y = 0

def Origin (book : Book A) (privateModulus : A → Int)
    (t : Int) (f : Option A) : Prop :=
  match f with
  | none => t=0
  | some i => ∃ a, Lift book privateModulus t i a

theorem Origin.code {book : Book A} {m : A → Int} {e : Int} {f : Option A}
    (h : Origin book m e f) : Close book.order e (book.atOpt f) 0 := by
  cases f with
  | none =>
    change e=0 at h
    rw [h]
    exact Close.refl _ _
  | some x =>
    change ∃ a, Lift book m e x a at h
    obtain ⟨_,hx⟩ := h
    exact hx.global

theorem relative_decode (book : Book A) (m : A → Int) (a : Int)
    {t e : Int} {x : A} {f : Option A}
    (later : Proposal book m t x a) (earlier : Origin book m e f) :
    (some x=f ∧ Close book.order (t-e) 0 0) ∨
    (book.decode (t-e) x f ∧ (t-e)%m x = a) := by
  have lift := later.global.sub earlier.code
  by_cases same : some x=f
  · rw [←same] at lift
    exact Or.inl ⟨same,by simpa [Book.atOpt,value] using lift⟩
  · right
    refine ⟨⟨same,lift⟩,?_⟩
    have clear : e%(m x)=0 := by
      cases f with
      | none =>
        change e=0 at earlier
        rw [earlier,Int.zero_emod]
      | some h =>
        change ∃ b, Lift book m e h b at earlier
        obtain ⟨_,prior⟩ := earlier
        exact prior.foreign _ (fun eq => same (congrArg some eq))
    have zero : Close (m x) e 0 0 := Close.of_eq_mod (by rw [clear,Int.zero_emod])
    have read := ((Close.refl t (m x)).sub zero).congr
    rwa [Int.sub_zero,later.localRead] at read

/-- Nonzero classes determine the candidate position without a table
of every lift in the receiving data. -/
theorem decoded_start {m : A → Int} {a : Int} {book : Book A}
    {t e d S c : Int} {x : A} {f : Option A}
    (later : Proposal book m t x a) (earlier : Origin book m e f)
    (different : some x ≠ f) (d0 : d=t-e) :
    book.decode d x f ∧
    c-d*S-d%m x = (c-t*S-a)+e*S := by
  have h := (relative_decode book m a later earlier).resolve_left
    (fun p => different p.1)
  rw [d0,h.2,Int.sub_mul]
  exact ⟨h.1,by omega⟩

/-- Any receiver readout giving at most one conflicting spare name at
a given relative lift burns at most two names on this sweep. -/
theorem spare_cost {T : Type} {centers : Int → Prop} (small : Small centers 2)
    (forbid : Int → T → Prop)
    (unique : ∀ z x y, forbid z x → forbid z y → x=y) :
    Small (fun h => ∃ d, centers d ∧ forbid d h) 2 :=
  small.bind (r := forbid) (fun z _ => Small.unique (unique z))

end GSH.Mix.Guards

