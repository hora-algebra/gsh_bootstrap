module

public import GSH.Mix.Vicinity

@[expose] public section

/-!
Blocking and loss at a passive right in §2.6. A single separated-family
bound suffices even for the union of both veto tests. The proof also
supplies the individual correctness implications when the fields of a
disagreement cannot be trusted.
-/

set_option autoImplicit false
namespace GSH.Mix.Filters
open GSH.Mix.Carry GSH.Mix.Holes GSH.Mix.External

variable {A Λ F B C X I : Type} {M : Nat} {d δ : Int}

structure Setup (A Λ F B C X I : Type) (M : Nat) (δ : Int) where
  names : Names A Λ F B C M
  box : Box Λ I
  book : Book X I
  meaning : ∀ l e, names.near l e ↔ book.near δ (box.coord l) (box.coord e)

namespace Setup
variable (s : Setup A Λ F B C X I M δ)
    {x : X} {l l₀ : Λ} {Z Z₀ : Slot F B C M d → Int}

/-- Candidate x uses a right at total l₀ against passive shift x.
The actual left shift y can be absent, corresponding to an active left. -/
def shifted (l₀ l : Λ) (x : X) (y : Option X) : Prop :=
  s.book.near δ (s.box.coord l)
    (fun i => s.box.coord l₀ i + s.book.shift δ y i - s.book.shift δ (some x) i)

def reject (x : X) (l₀ : Λ) (Z₀ : Slot F B C M d → Int) : Prop :=
  ∃ l y, some x≠y ∧ s.shifted l₀ l x y ∧
    ∃ w u k, (y=none ∨ k=none) ∧ s.names.witness (2*δ) l Z₀ w u k

theorem distinguish (p : 0≤δ)
    {m : Λ} {y v : Option X} {u : X} (left : some x≠y) (right : some u≠v)
    (near : s.shifted l₀ l x y) (near' : s.shifted l₀ m u v) (diff : x≠u) :
    s.names.separated l m := by
  intro e el em
  apply diff
  refine (s.book.separated p left right ?_).1
  intro i
  have a := (s.meaning _ _).mp el i
  have b := (s.meaning _ _).mp em i
  have z := ((near i).symm.trans a).via ((near' i).symm.trans b)
  have cap : δ+δ+(δ+δ) ≤ 20*(δ+1) := by omega
  have h := z.mono cap
  dsimp at h
  rw [show s.box.coord l₀ i+s.book.shift δ y i-s.book.shift δ (some x) i=
      s.book.shift δ y i-s.book.shift δ (some x) i+s.box.coord l₀ i by omega,
    show s.box.coord l₀ i+s.book.shift δ v i-s.book.shift δ (some u) i=
      s.book.shift δ v i-s.book.shift δ (some u) i+s.box.coord l₀ i by omega] at h
  exact h.cancel

/-- With zero included in the address code, the *combined* loss per
foreign module is at most 69. This implies the budget 138 of §2.6. -/
theorem loss (p : Size d (2*δ)) (l₀ : Λ) (Z₀ : Slot F B C M d → Int) :
    Small (fun x => s.reject x l₀ Z₀) 69 := by
  let test := fun x l => ∃ y, some x≠y ∧ s.shifted l₀ l x y
  have nonneg : 0≤δ := by have := p.pos; omega
  have sep : ∀ x u l m, x≠u → test x l → test u m → s.names.separated l m := by
    rintro x u l m ne ⟨y,a,b⟩ ⟨v,c,f⟩
    exact s.distinguish nonneg a c b f ne
  apply (s.names.loss p test sep Z₀).implies
  rintro x ⟨l,y,ne,sh,w,u,k,_,h⟩
  exact ⟨l,⟨y,ne,sh⟩,w,u,k,h⟩

theorem loss_by_copy {J : Type} (p : Size d (2*δ)) (l₀ : Λ)
    (Z₀ : Slot F B C M d → Int) (candidate : J → X)
    (distinct : ∀ i j, candidate i=candidate j → i=j) :
    Small (fun j => s.reject (candidate j) l₀ Z₀) 69 :=
  (s.loss p l₀ Z₀).inverse candidate (fun _ h => h) (fun i j _ _ => distinct i j)

theorem force_no_active (p : Size d (2*δ)) {w u v : A}
    (offset : s.book.near δ (s.box.coord l) (fun i =>
      s.box.coord (s.names.claim v) i+s.book.shift δ (some x) i))
    (right : ∀ i, Role.right d (s.names.role i v) (Z₀ i))
    (observed : ∀ i, Close (order d) (Z i) (Z₀ i) δ) :
    ¬s.names.witness δ l Z w u none := by
  have far : ¬s.names.near l (s.names.claim v) := by
    intro near
    apply s.book.nonzero (δ:=δ) (by have := p.pos; omega) x
    intro i
    have aa := (offset i).symm.trans ((s.meaning _ _).mp near i)
    obtain ⟨k,a,b⟩ := aa
    dsimp at a b
    have := p.pos
    exact ⟨k,by omega,by omega⟩
  intro accept
  apply s.names.passive_left (w:=w) (u:=u) p far right
  refine ⟨accept.1,accept.2.1,?_⟩
  intro i code
  obtain ⟨a,b,c,ha,hb,hc,eq⟩ := accept.2.2 i code
  exact ⟨a,b,c,ha,hb,hc,((observed i).symm.trans eq).mono (by omega)⟩

theorem force_no_passive {w u : A} {k : Option A} {y : Option X}
    (allowed : ¬s.reject x l₀ Z₀)
    (neq : some x≠y)
    (offset : s.shifted l₀ l x y)
    (blank : y=none ∨ k=none)
    (observed : ∀ i, ∃ a, s.names.subLeft i k a ∧
      Close (order d) (Z i) (a+Z₀ i) δ) :
    ¬s.names.witness δ l Z w u none := by
  intro accept
  apply allowed
  refine ⟨l,y,neq,offset,w,u,k,blank,accept.1,accept.2.1,?_⟩
  intro i code
  obtain ⟨a,b,c,ha,hb,hc,eq⟩ := accept.2.2 i code
  obtain ⟨t,ht,near⟩ := observed i
  have zero : c=0 := hc
  rw [zero,Int.sub_zero] at eq
  obtain ⟨j,lo,hi⟩ := near.symm.trans eq
  exact ⟨a,b,t,ha,hb,ht,j,by omega,by omega⟩

theorem force_active {w u : A} (diff : u≠w)
    (offset : s.book.near δ (s.box.coord l) (s.box.coord (s.names.claim w)))
    (observed : ∀ i, ∃ a b, Role.left d (s.names.role i u) a ∧
      Role.right d (s.names.role i w) b ∧ Close (order d) (Z i) (a+b) δ) :
    s.names.witness δ l Z w u none := by
  refine ⟨(s.meaning _ _).mpr offset,diff,?_⟩
  intro i _
  obtain ⟨a,b,ha,hb,e⟩ := observed i
  exact ⟨a,b,0,ha,hb,rfl,by rw [Int.sub_zero]; exact e⟩

end Setup
end GSH.Mix.Filters
