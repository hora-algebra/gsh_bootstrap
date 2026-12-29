module

public import GSH.Mix.Period

@[expose] public section

/-!
Low-period windows, their continuations, and the past trigger needed
for a large-period alignment. No minimality of a local period is assumed.
-/

set_option autoImplicit false
namespace GSH.Mix.Runs
open GSH.Mix.Period GSH.Mix.Residues

variable {A : Type} {f g : Int → A} {l r p q L Q B H : Int}

def Local (l r p : Int) (f : Int → A) :=
  ∀ i, l≤i → i+p<r → f (i+p)=f i

def Low (Q l r : Int) (f : Int → A) :=
  ∃ p g, 0<p ∧ p≤Q ∧ Periodic p g ∧ Same l r f g

theorem restrict {u v : Int} (h : Low Q l r f) (a : l≤u) (b : v≤r) :
    Low Q u v f := by
  obtain ⟨k,g,pk,cap,per,eq⟩ := h
  exact ⟨k,g,pk,cap,per,fun i lo hi => eq i (by omega) (by omega)⟩

theorem extend (pos : 0<p) (h : Local l r p f) :
    ∃ g, Periodic p g ∧ Same l r f g := by
  let g i := f (l+(i-l)%p)
  have per : Periodic p g := by
    intro i
    unfold g
    rw [show i+p-l=i-l+p by omega,Int.add_emod_right]
  refine ⟨g,per,?_⟩
  intro i lo hi
  suffices ∀ n : Nat, ∀ j, l≤j → j<r → (j-l).toNat=n → f j=g j from
    this (i-l).toNat i lo hi rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro j a b e
    by_cases small : j-l<p
    · unfold g
      rw [Int.emod_eq_of_lt (by omega) small,show l+(j-l)=j by omega]
    · have prev := ih (j-p-l).toNat (by omega) (j-p) (by omega) (by omega) rfl
      have one := h (j-p) (by omega) (by omega)
      have two := per (j-p)
      rw [Int.sub_add_cancel] at one two
      rw [one,prev,two]

theorem walk {P : Int → Prop} (a : P l) (order : l≤r)
    (step : ∀ x, l≤x → x<r → P x → P (x+1)) : P r := by
  have h : ∀ n : Nat, l+n≤r → P (l+n) := by
    intro n
    induction n with
    | zero => intro _; simpa using a
    | succ n ih =>
      intro le
      rw [show l+(n.succ:Int)=l+n+1 by omega]
      exact step _ (by omega) (by omega) (ih (by omega))
  have end₀ := h (r-l).toNat (by omega)
  rwa [show l+((r-l).toNat:Int)=r by omega] at end₀

/-- Consecutive low-period windows determine one phased word. -/
theorem chain (len : 2*Q+1≤L) (nonempty : l≤r)
    (every : ∀ t, l≤t → t≤r → Low Q (t-L) t f) :
    Low Q (l-L) r f := by
  apply walk (P:=fun t => Low Q (l-L) t f) (every l (by omega) nonempty) nonempty
  intro t left right known
  obtain ⟨u,g,pu,cu,a,e⟩ := known
  obtain ⟨v,h,pv,cv,b,z⟩ := every (t+1) (by omega) (by omega)
  have same : g=h := fine_wilf (l:=t+1-L) (r:=t) pu pv a b (by omega)
    (fun i lo hi => (e i (by omega) hi).symm.trans (z i lo (by omega)))
  subst h
  refine ⟨u,g,pu,cu,a,?_⟩
  intro i lo hi
  by_cases old : i<t
  · exact e i lo old
  · exact z i (by omega) hi

theorem clash (high : Least q f) (large : Q<q)
    (span : l+q+Q≤r) : ¬ Low Q l r f := by
  rintro ⟨v,g,pv,cv,b,e⟩
  have same := fine_wilf high.1 pv high.2.1 b (by omega) e
  subst g
  have := high.2.2 _ pv b
  omega

theorem obstruction (high : Least q f) (large : Q<q) (len : 2*Q+1≤L)
    (start : Int) :
    ∃ t, start≤t ∧ ¬Low Q (t-L) t f := by
  by_cases yes : ∃ t, start≤t ∧ ¬Low Q (t-L) t f
  · exact yes
  have every : ∀ t, start≤t → t≤start+q+Q+L → Low Q (t-L) t f := by
    intro t lo _
    exact Classical.byContradiction (fun no => yes ⟨t,lo,no⟩)
  by_cases pos : 0<Q
  · have h := chain len (by omega : start≤start+q+Q+L) every
    exact False.elim (clash high large (by omega) h)
  · obtain ⟨_,_,p,b,_⟩ := Classical.byContradiction
      (show ¬¬Low Q (start-L) start f from fun no => yes ⟨start,by omega,no⟩)
    omega

theorem earliest {P : Int → Prop} (ex : ∃ t, l≤t ∧ P t) :
    ∃ t, l≤t ∧ P t ∧ ∀ i, l≤i → i<t → ¬P i := by
  obtain ⟨a,h,p⟩ := ex
  suffices ∀ n : Nat, ∀ x, (x-l).toNat=n → l≤x → P x →
      ∃ t, l≤t ∧ P t ∧ ∀ i, l≤i → i<t → ¬P i from
    this _ a rfl h p
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro x eq range hx
    by_cases before : ∃ y, l≤y ∧ y<x ∧ P y
    · obtain ⟨y,lo,hi,hit⟩ := before
      exact ih (y-l).toNat (by omega) y rfl lo hit
    exact ⟨x,range,hx,fun y lo hi hit => before ⟨y,lo,hi,hit⟩⟩


/-- A large periodic word has a past marker preceded by a long
suffix with no small-period extension. The only marker hypothesis is
the explicit key coverage of the reflected §3.1 lemma. -/
theorem marker (high : Least q f) (large : Q<q)
    (pb : 2≤B) (small : B≤Q) (P : Int → Prop)
    (cover : ∀ t, ¬Low (B-1) (t-20*B) t f →
         ∃ z, P z ∧ t+37*B≤z ∧ z≤t+43*B) :
    ∃ z, P z ∧ ¬Low Q (z-300*Q) z f := by
  obtain ⟨h,_,bad⟩ := obstruction high large (by omega : 2*Q+1≤4*Q) 0
  obtain ⟨t,lo,key,old⟩ := earliest
    (obstruction high (by omega : B-1<q) (by omega : 2*(B-1)+1≤20*B) h)
  obtain ⟨z,mark,early,late⟩ := cover t key
  refine ⟨z,mark,?_⟩
  intro low
  by_cases near : t≤h+4*Q
  · exact bad (restrict low (by omega) (by omega))
  have before : ∀ j, h≤j → j≤t-1 → Low (B-1) (j-20*B) j f := by
    intro j a b
    exact Classical.byContradiction (old j a (by omega))
  obtain ⟨v,g,pv,cv,per,common⟩ := chain (by omega : 2*(B-1)+1≤20*B)
    (show h≤t-1 by omega) before
  obtain ⟨u,k,pu,cu,pk,all⟩ := low
  have equal : g=k := fine_wilf (l:=t-4*Q) (r:=t-1) pv pu per pk
    (by omega) (fun i a b => (common i (by omega) b).symm.trans (all i (by omega) (by omega)))
  subst k
  exact key ⟨v,g,pv,cv,per,fun i a b => all _ (by omega) (by omega)⟩

theorem extend_bad (_p : 0<Q) {z c : Int}
    (bad : ¬Low Q (z-300*Q) z f) (a : z≤c) (b : c≤z+100*Q) :
    ¬Low Q (c-400*Q) c f := fun h => bad (restrict h (by omega) a)

end GSH.Mix.Runs
