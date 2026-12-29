module

public import GSH.Mix.Tally

@[expose] public section

/-!
A directed graph of out-degree at most one on 3*k distinct
vertices has an independent family of k vertices. The graph
does not have to be restricted to the chosen list in advance.
Incoming edges are counted only within the current list.
-/
set_option autoImplicit false
namespace GSH.Addresses
noncomputable section
open Classical Mix
variable {I : Type} {l : List I} {k : Nat} {x y : I}

variable {arc : I → I → Prop}

def Sparse (arc : I → I → Prop) :=
  (∀ x, ¬arc x x) ∧ ∀ x, Mix.Small (arc x) 1

theorem Sparse.pick (s : Sparse arc) (nd : l.Nodup) (wide : 0<l.length) :
    ∃ x, x ∈ l ∧ hits l (fun y => arc y x) ≤ 1 := by
  have h : score l (fun x => hits l (arc x)) ≤ 1*l.length :=
    score_upper (fun x _ => (s.2 x).hitsBound nd)
  rw [score_dual l l arc] at h
  apply byContradiction
  intro q
  have u : 2*l.length ≤ 1*score l (fun x => hits l (fun y => arc y x)) :=
    score_lower (by
      intro x hx
      rw [Nat.one_mul]
      exact Nat.lt_of_not_ge (fun b => q ⟨x,hx,b⟩))
  omega

theorem Sparse.remove (s : Sparse arc) (nd : l.Nodup) (wide : 0<l.length) :
    ∃ x, x ∈ l ∧ ∃ t : List I, t.Nodup ∧ l.length ≤ t.length+3 ∧
      ∀ y, y ∈ t → y ∈ l ∧ y≠x ∧ ¬arc y x ∧ ¬arc x y := by
  obtain ⟨x,a,b⟩ := s.pick nd wide
  let near (y : I) := y=x ∨ arc y x ∨ arc x y
  let r := fun y => decide (near y)
  have left : Mix.Small (fun y => y=x) 1 :=
    Mix.Small.unique (fun _ _ i j => i.trans j.symm)
  have right : Mix.Small (fun y => y ∈ l ∧ arc y x) 1 := by
    unfold hits at b
    rw [List.countP_eq_length_filter] at b
    exact ⟨_,b,by rintro y ⟨v,e⟩; exact List.mem_filter.mpr ⟨v,decide_eq_true e⟩⟩
  have loss : (l.filter r).length ≤ 1+(1+1) := by
    apply (left.or (right.or (s.2 x))).test (List.filter_sublist.nodup nd)
    intro y hy
    obtain ⟨m,e⟩ := List.mem_filter.mp hy
    rcases of_decide_eq_true e with e | e | e
    · exact .inl e
    · exact .inr (.inl ⟨m,e⟩)
    · exact .inr (.inr e)
  refine ⟨x,a,l.filter (fun y => !r y),List.filter_sublist.nodup nd,?_,?_⟩
  · have v := (List.filter_append_perm r l).length_eq
    rw [List.length_append] at v
    omega
  intro y hy
  obtain ⟨m,e⟩ := List.mem_filter.mp hy
  have v : ¬near y := fun b => by simp [r,b] at e
  exact ⟨m,fun a => v (.inl a), fun a => v (.inr (.inl a)),fun a => v (.inr (.inr a))⟩

structure Family (arc : I → I → Prop) (l : List I) (k : Nat) where
  vertex : Fin k → I
  inside : ∀ i, vertex i ∈ l
  distinct : ∀ i j, vertex i=vertex j → i=j
  separate : ∀ i j, ¬arc (vertex i) (vertex j)

theorem Sparse.extract (s : Sparse arc) (nd : l.Nodup) (wide : 3*k≤l.length) :
    Nonempty (Family arc l k) := by
  induction k generalizing l with
  | zero => exact ⟨⟨Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩⟩
  | succ k ih =>
    obtain ⟨x,a,t,d,len,safe⟩ := s.remove nd (by omega)
    obtain ⟨u⟩ := ih d (by omega)
    have v (i) := safe _ (u.inside i)
    refine ⟨⟨Fin.cases (motive:=fun _ => I) x u.vertex,?_,?_,?_⟩⟩
    · intro i
      cases i using Fin.cases with
      | zero => exact a
      | succ i => exact (v i).1
    · intro i j e
      cases i using Fin.cases <;> cases j using Fin.cases
      · rfl
      · exact False.elim ((v _).2.1 e.symm)
      · exact False.elim ((v _).2.1 e)
      · exact congrArg Fin.succ (u.distinct _ _ e)
    · intro i j
      cases i using Fin.cases <;> cases j using Fin.cases
      · exact s.1 _
      · exact (v _).2.2.2
      · exact (v _).2.2.1
      · exact u.separate _ _

end
end GSH.Addresses

