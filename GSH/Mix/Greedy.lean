module

public import GSH.Mix.Independent

@[expose] public section

/-!
Induced graphs of bounded outgoing degree. In the filter application
a vertex is a target and may name a source and a subtractor.
-/

set_option autoImplicit false
namespace GSH.Mix.Greedy

variable {A : Type} {n d : Nat} {l : List A} {r : A → A → Prop}

theorem incoming (nd : l.Nodup) (nz : 0 < l.length)
    (deg : ∀ x, x ∈ l → Small (r x) d) :
    ∃ x, x ∈ l ∧ hits l (fun y => r y x) ≤ d := by
  by_cases ex : ∃ x, x ∈ l ∧ hits l (fun y => r y x) ≤ d
  · exact ex
  have high : score l (fun x => hits l (r x)) ≤ d*l.length :=
    score_upper (fun x hx => (deg x hx).hitsBound nd)
  rw [score_dual] at high
  have low : (d+1)*l.length ≤ 1*score l (fun x => hits l (fun y => r y x)) := by
    apply score_lower
    intro x hx
    have no : ¬hits l (fun y => r y x) ≤ d := fun h => ex ⟨x,hx,h⟩
    omega
  rw [Nat.add_mul,Nat.one_mul] at low
  omega

theorem hitSet {p : A → Prop} (h : hits l p ≤ n) :
    Small (fun x => x ∈ l ∧ p x) n := by
  classical
  unfold hits at h
  rw [List.countP_eq_length_filter] at h
  refine ⟨_,h,?_⟩
  intro x p
  exact List.mem_filter.mpr ⟨p.1,decide_eq_true p.2⟩

structure Independent (r : A → A → Prop) (n : Nat) (l z : List A) : Prop where
  nodup : z.Nodup
  size : z.length=n
  sub : ∀ x, x ∈ z → x ∈ l
  free : ∀ x y, x ∈ z → y ∈ z → r x y → x=y

theorem extract (nd : l.Nodup) (big : (2*d+1)*n ≤ l.length)
    (deg : ∀ x, x ∈ l → Small (r x) d) : ∃ z, Independent r n l z := by
  classical
  induction n generalizing l with
  | zero => exact ⟨[],⟨by simp,rfl,by simp,by simp⟩⟩
  | succ n ih =>
    rw [Nat.mul_succ] at big
    obtain ⟨x,hx,inc⟩ := incoming nd (by omega) deg
    let lost := fun y => y=x ∨ r x y ∨ r y x
    have one : Small (fun y => y=x) 1 := Small.unique (fun _ _ a b => a.trans b.symm)
    have cost : Small (fun y => y ∈ l ∧ lost y) (1+(d+d)) := by
      apply (one.or ((deg x hx).or (hitSet inc))).implies
      intro y hy
      rcases hy.2 with eq | out | back
      · exact Or.inl eq
      · exact Or.inr (Or.inl out)
      · exact Or.inr (Or.inr ⟨hy.1,back⟩)
    let rest := l.filter fun y => decide (¬lost y)
    have retain : ∀ y, y ∈ rest → y ∈ l ∧ ¬lost y := by
      intro y hy
      exact ⟨(List.mem_filter.mp hy).1,of_decide_eq_true (List.mem_filter.mp hy).2⟩
    have left : (2*d+1)*n ≤ rest.length := by
      have stay : Small (fun y => y ∈ rest) rest.length := ⟨rest,by omega,fun _ h => h⟩
      have count := (cost.or stay).test nd (by
        intro y hy
        by_cases a : lost y
        · exact Or.inl ⟨hy,a⟩
        · exact Or.inr (List.mem_filter.mpr ⟨hy,decide_eq_true a⟩))
      omega
    obtain ⟨z,good⟩ := ih (l := rest) (List.filter_sublist.nodup nd) left
      (fun y hy => deg y (retain y hy).1)
    have kept : ∀ y, y ∈ z → ¬lost y := fun y hy => (retain y (good.sub y hy)).2
    have fresh : x ∉ z := fun h => kept x h (Or.inl rfl)
    refine ⟨x::z,List.nodup_cons.mpr ⟨fresh,good.nodup⟩,?_,?_,?_⟩
    · rw [List.length_cons,good.size]
    · intro y hy
      rcases List.mem_cons.mp hy with eq | mem
      · exact eq.symm ▸ hx
      · exact (retain _ (good.sub y mem)).1
    · intro y w hy hw rel
      rcases List.mem_cons.mp hy with eq | ym
      · subst y
        rcases List.mem_cons.mp hw with e | wm
        · exact e.symm
        · exact False.elim (kept w wm (Or.inr (Or.inl rel)))
      · rcases List.mem_cons.mp hw with e | wm
        · subst w
          exact False.elim (kept y ym (Or.inr (Or.inr rel)))
        · exact good.free _ _ ym wm rel

theorem positions (nd : l.Nodup) :
    ∃ f : A → Nat, ∀ j, j<l.length → ∃ x, x ∈ l ∧ f x=j := by
  classical
  induction l with
  | nil => exact ⟨fun _ => 0,by simp⟩
  | cons x xs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    obtain ⟨f,hit⟩ := ih tail
    refine ⟨fun y => if y=x then xs.length else f y,?_⟩
    intro j hj
    rw [List.length_cons] at hj
    by_cases e : j=xs.length
    · exact ⟨x,by simp,by simp [e]⟩
    · obtain ⟨y,hy,eq⟩ := hit j (by omega)
      have diff : y≠x := fun a => fresh (a ▸ hy)
      exact ⟨y,by simp [hy],by simp [diff,eq]⟩

end GSH.Mix.Greedy
