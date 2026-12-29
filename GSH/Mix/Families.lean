module

public import GSH.Mix.Digits
public import GSH.Mix.Patterns

@[expose] public section

/-!
Constructive filtering coordinates for §2.6. Each coordinate stores at
most fourteen binary pattern tests for selected concrete names and
their claims. No product depending exponentially on either variable
alphabet is required. M bounds the number of claims in one ball.
-/

set_option autoImplicit false
namespace GSH.Mix.Filters
open GSH.Mix.Patterns

structure Names (A Λ F B C : Type) (M : Nat) where
  tag : Codes A B
  ext : Codes Λ C
  name : A → F
  claim : A → Λ
  near : Λ → Λ → Prop
  width : ∀ l, Small (near l) M

abbrev Row (F B C : Type) := Test B × F × Test C × Role

variable {A Λ F B C : Type} {M H G L : Nat} {d : Int}
def good (M : Nat) (d : Int) (t : Row F B C) : Prop :=
  t.1.length ≤ 42 ∧ t.2.2.1.length ≤ 14*M ∧ Role.legal d t.2.2.2

def legal (M : Nat) (d : Int) (l : List (Row F B C)) : Prop :=
  l.length ≤ 14 ∧ All (good M d) l

abbrev Slot (F B C : Type) (M : Nat) (d : Int) :=
  { l : List (Row F B C) // legal M d l }

def rowCost (M H G L : Nat) (d : Int) :=
  (2*H+1)^42*(L*((2*G+1)^(14*M)*(3+(7*d).toNat)))

def cost (M H G L : Nat) (d : Int) := (rowCost M H G L d+1)^14

theorem test_bound (bits : Small (fun _ : B => True) H) (n : Nat) :
    Small (fun t : Test B => t.length≤n) ((2*H+1)^n) := by
  have bool : Small (fun _ : Bool => True) 2 :=
    ⟨[true,false],by simp,by intro x _; cases x <;> simp⟩
  have pair : Small (fun _ : B × Bool => True) (2*H) := by
    apply (combine (fun y x => (x,y)) bool bits).implies
    exact fun t _ => ⟨t.2,t.1,trivial,trivial,rfl⟩
  exact (bounded_lists pair n).implies (fun _ h => ⟨h,fun _ _ => trivial⟩)

theorem row_bound (M : Nat) (d : Int)
    (b : Small (fun _ : B => True) H) (c : Small (fun _ : C => True) G)
    (f : Small (fun _ : F => True) L) :
    Small (good (F:=F) (B:=B) (C:=C) M d) (rowCost M H G L d) := by
  let p := combine Prod.mk (test_bound c (14*M)) (Role.count d)
  let q := combine Prod.mk f p
  apply (combine Prod.mk (test_bound b 42) q).implies
  intro t ht
  exact ⟨t.1,t.2,ht.1,⟨_,_,trivial,⟨_,_,ht.2.1,ht.2.2,rfl⟩,rfl⟩,rfl⟩

theorem slot_bound (M : Nat) (d : Int)
    (b : Small (fun _ : B => True) H) (c : Small (fun _ : C => True) G)
    (f : Small (fun _ : F => True) L) :
    Small (fun _ : Slot F B C M d => True) (cost M H G L d) :=
  (bounded_lists (row_bound M d b c f) 14).inverse Subtype.val
    (fun x _ => x.property) (fun _ _ _ _ h => Subtype.ext h)

namespace Names
variable (q : Names A Λ F B C M)
def matchesRow (t : Row F B C) (x : A) : Prop :=
  q.tag.accepts t.1 x ∧ q.name x=t.2.1 ∧ q.ext.accepts t.2.2.1 (q.claim x)

open Classical in
noncomputable def lookup (x : A) : List (Row F B C) → Role
 | [] => .blank
 | t :: ts => if q.matchesRow t x then t.2.2.2 else lookup x ts

noncomputable def role (i : Slot F B C M d) (x : A) := q.lookup x i.val

theorem support {l : List (Row F B C)} {x : A} (h : q.lookup x l≠.blank) :
    ∃ t, t ∈ l ∧ q.matchesRow t x ∧ t.2.2.2=q.lookup x l := by
  induction l with
  | nil => exact False.elim (h rfl)
  | cons t ts ih =>
    by_cases test : q.matchesRow t x
    · exact ⟨t,by simp,test,by rw [lookup,ite_eq_left test]⟩
    rw [lookup,ite_eq_right test] at h ⊢
    obtain ⟨a,ha,u,v⟩ := ih h
    exact ⟨a,by simp [ha],u,v⟩

theorem role_ok (i : Slot F B C M d) (x : A) : Role.legal d (q.role i x) := by
  by_cases blank : q.role i x=.blank
  · rw [blank]
    exact trivial
  obtain ⟨t,ht,_,e⟩ := q.support (l := i.val) blank
  unfold role
  rw [← e]
  exact (i.property.2 _ ht).2.2

theorem labels (i : Slot F B C M d) :
    Small (fun a => ∃ x, q.role i x≠.blank ∧ q.name x=a) 14 := by
  refine ⟨i.val.map (fun t => t.2.1),by rw [List.length_map]; exact i.property.1,?_⟩
  rintro a ⟨x,h,e⟩
  obtain ⟨t,ht,test,_⟩ := q.support (l := i.val) h
  exact List.mem_map.mpr ⟨t,ht,test.2.1.symm.trans e⟩

def designated (i : Slot F B C M d) (l : Λ) (a : F) : Prop :=
  ∀ y, q.near l (q.claim y) → q.name y ≠ a → q.role i y=.blank

def outside (l : List A) (W : List Λ) (y : A) : Prop :=
  q.claim y ∈ W ∧ ∀ x, x ∈ l → q.claim y=q.claim x → q.name y≠q.name x

theorem build {pool : List A} {W : List Λ}
    (s : pool.length ≤ 42) (u : W.length ≤ 14*M)
    {l : List A} (nd : l.Nodup) (inside : ∀ x, x ∈ l → x ∈ pool)
    (g : A → Role) (ok : ∀ x, x ∈ l → Role.legal d (g x)) :
    ∃ rows : List (Row F B C), rows.length=l.length ∧ All (good M d) rows ∧
      (∀ y, y ∈ pool → y ∈ l → q.lookup y rows=g y) ∧
      (∀ y, y ∈ pool → y ∉ l → q.lookup y rows=.blank) ∧
      (∀ y, q.outside l W y → q.lookup y rows=.blank) := by
  induction l with
  | nil => exact ⟨[],rfl,by simp [All],by simp,by simp [lookup],by simp [lookup]⟩
  | cons x xs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    obtain ⟨ts,len,tok,assigned,blank,beyond⟩ := ih tail
      (fun y hy => inside y (by simp [hy])) (fun y hy => ok y (by simp [hy]))
    obtain ⟨p,pl,py,po⟩ := q.tag.pick x pool
    obtain ⟨b,bl,byes,bo⟩ := q.ext.pick (q.claim x) W
    let t : Row F B C := (p,q.name x,b,g x)
    have match_x : q.matchesRow t x := ⟨py,rfl,byes⟩
    have match_only : ∀ y, y ∈ pool → q.matchesRow t y → y=x :=
      fun y yp h => po y yp h.1
    refine ⟨t::ts,by simp [len],?_,?_,?_,?_⟩
    · intro a ha
      rcases List.mem_cons.mp ha with eq | mem
      · subst a
        exact ⟨Nat.le_trans pl s,Nat.le_trans bl u,ok x (by simp)⟩
      · exact tok _ mem
    · intro y yp hy
      rcases List.mem_cons.mp hy with eq | mem
      · subst y
        rw [lookup,ite_eq_left match_x]
      · have no : ¬q.matchesRow t y := fun h => fresh ((match_only y yp h) ▸ mem)
        rw [lookup,ite_eq_right no]
        exact assigned y yp mem
    · intro y yp no
      have miss : ¬q.matchesRow t y := fun h => no (List.mem_cons.mpr
        (Or.inl (match_only y yp h)))
      rw [lookup,ite_eq_right miss]
      exact blank y yp (fun h => no (List.mem_cons.mpr (Or.inr h)))
    · intro y h
      have miss : ¬q.matchesRow t y := fun a => h.2 x (by simp)
        (bo _ h.1 a.2.2) a.2.1
      rw [lookup,ite_eq_right miss]
      exact beyond y ⟨h.1,fun z hz => h.2 z (by simp [hz])⟩

/-- Simultaneously prescribe a mask on at most fourteen tags, reserve
the other tested names to have left zero, and protect all the specified
classes, even against other tags with the same code pattern. -/
theorem install {pool : List A} {sites : List Λ}
    (s : pool.length ≤ 42) (u : sites.length ≤ 14)
    {l : List A} (nd : l.Nodup) (len : l.length ≤ 14)
    (inside : ∀ x, x ∈ l → x ∈ pool)
    (g : A → Role) (ok : ∀ x, x ∈ l → Role.legal d (g x)) :
    ∃ i : Slot F B C M d,
      (∀ y, y ∈ l → q.role i y=g y) ∧
      (∀ y, y ∈ pool → y ∉ l → q.role i y=.blank) ∧
      (∀ e, e ∈ sites → ∀ a, (∀ x, x ∈ l → q.near e (q.claim x) → q.name x=a) →
        q.designated i e a) := by
  obtain ⟨W,lenW,cover⟩ := (Small.overList (r := q.near) sites
      (fun e _ => q.width e)).mono (Nat.mul_le_mul_right M u)
  obtain ⟨ts,size,good,assign,zero,guard⟩ := q.build s lenW nd inside g ok
  let i : Slot F B C M d := ⟨ts,by omega,good⟩
  refine ⟨i,fun y hy => assign y (inside y hy) hy,zero,?_⟩
  intro e he a fit y near diff
  apply guard y
  refine ⟨cover _ ⟨e,he,near⟩,?_⟩
  intro x hx eq alike
  rw [eq] at near
  exact diff (alike.trans (fit _ hx near))

end Names
end GSH.Mix.Filters
