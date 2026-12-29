module

public import GSH.Mixed.Core.Window

@[expose] public section

/-!
Making the domination radius harmless in §28.3. A literal strip
without a long aligned repetition has a real site in every test
window, using only its internal tests. The local phase convention
is arbitrary provided there is an aligned start in a full period.
-/
set_option autoImplicit false
namespace GSH.Sites
variable {s : Scale} {A : Type} {f : Nat → A} {a b c i j M : Nat}

theorem Per.more {p : Nat} (p0 : 0<p) (room : a+2*s.g ≤ b)
    (small : p < s.g) (old : Per f a b p) (last : Low s f (b+1-20*s.g) (b+1)) :
    Per f a (b+1) p := by
  obtain ⟨q,pos,cap,tail⟩ := last
  have e := extend p0 pos (by omega) (by omega) (by omega) old tail
  intro u lo hi
  by_cases eq : u+p=b
  · rwa [eq,show u=b-p by omega]
  · exact old _ lo (by omega)

theorem join (ord : a ≤ b)
    (allLow : ∀ i, a ≤ i → i ≤ b → Low s f i (i+20*s.g)) :
    Low s f a (b+20*s.g) := by
  induction ord with
  | refl => exact allLow a (Nat.le_refl _) (Nat.le_refl _)
  | @step b order ih =>
    have ord : a ≤ b := order
    obtain ⟨p,pos,cap,old⟩ := ih (fun i l r => allLow _ l (by omega))
    have k := allLow (b+1) (by omega) (Nat.le_refl _)
    rw [show b+1+20*s.g=b+20*s.g+1 by omega] at k
    have last : Low s f (b+20*s.g+1-20*s.g) (b+20*s.g+1) := by
      rwa [show b+20*s.g+1-20*s.g=b+1 by omega]
    refine ⟨p,pos,cap,?_⟩
    rw [show b.succ+20*s.g=b+20*s.g+1 by omega]
    exact old.more pos (by omega) cap last

def Alignment (A : Type) := (Nat → A) → Nat → Nat → Prop

/-- Can use a smaller period if the proposed local period is
not the least one. No common alignment across windows is needed. -/
def Canonical (s : Scale) (guide : Alignment A) : Prop :=
  ∀ f a b, a+2*s.g ≤ b → Low s f a b →
    ∃ p i, 0 < p ∧ p < s.g ∧ a ≤ i ∧ i < a+p ∧ guide f p i ∧ Per f a b p

def NoPower (s : Scale) (f : Nat → A) (guide : Alignment A) (M a b : Nat) : Prop :=
  ∀ p i, 0<p → p < s.g → a ≤ i → i+M*p ≤ b → guide f p i → ¬ Per f i (i+M*p) p

variable {guide : Alignment A}

theorem NoPower.sub (h : NoPower s f guide M a b) (l : a ≤ i) (r : j ≤ b) :
    NoPower s f guide M i j := by
  intro p k pos cap lo hi mark
  exact h _ _ pos cap (by omega) (by omega) mark

theorem NoPower.key (rule : Canonical s guide) (h : NoPower s f guide M a b)
    (l : a ≤ i) (r : j+20*s.g ≤ b) (use : i+M*(s.g-1) ≤ j) :
    ∃ k, i ≤ k ∧ k ≤ j ∧ Key s f k := by
  apply Classical.byContradiction
  intro none
  have allLow : ∀ k, i ≤ k → k ≤ j → Low s f k (k+20*s.g) := by
    intro k lo hi
    apply Classical.byContradiction
    exact fun bad => none ⟨k,lo,hi,bad⟩
  obtain ⟨p,t,pos,cap,lo,hi,mark,per⟩ :=
    rule _ _ _ (by omega) (join (by omega) allLow)
  have := Nat.mul_le_mul_left M (show p ≤ s.g-1 by omega)
  apply h p t pos cap (by omega) (by omega) mark
  intro u hu hv
  exact per _ (by omega) (by omega)

namespace Minima
variable (C : Coding A)

theorem short_priority {p : Nat} (length : a+20*s.g ≤ b)
    (pos : 0 < p) (small : p < s.g) (run : Per f a b p) (bad : f b ≠ f (b-p)) :
    chosen s C f (b+1-20*s.g) := by
  apply top
  · rintro ⟨q,pq,lq,t⟩
    exact bad (extend pos pq (by omega) (by omega) (by omega) run t)
  · unfold high
    rw [show b+1-20*s.g+(20*s.g-1)=b by omega]
    exact ⟨p,pos,small,fun _ l r => run _ (by omega) r⟩

theorem after_failure {p : Nat} (length : a+21*s.g ≤ b)
    (pos : 0 < p) (small : p < s.g) (run : Per f a b p) (bad : f b ≠ f (b-p)) :
    past s C f (b+1+40*s.g) := by
  refine ⟨by omega,?_⟩
  rw [show b+1+40*s.g-60*s.g=b+1-20*s.g by omega]
  exact short_priority C (a:=a) (by omega) pos small run bad

structure Reach (s : Scale) (C : Coding A) (M L : Nat) : Prop where
  length : 2*span s C + M*(s.g-1) + 1000*s.δ ≤ L

variable {T : Raw s} {L endCut : Nat}

theorem reached (rule : Canonical s guide) (enough : Reach s C M L)
    (clear : NoPower s f guide M a (a+L))
    (full : a+L ≤ T.stop) (room : T.stop ≤ endCut)
    (spec : ∀ z, T.signal z ↔ active s C f endCut z) :
    ∃ z, T.signal z ∧ a+10*s.δ ≤ z ∧ z+10*s.δ < a+L := by
  let o := a+20*s.δ+span s C
  have := enough.length
  have := s.enough
  have := s.large
  have := s.gap
  obtain ⟨k,lo,hi,kx⟩ := clear.key (i:=o) (j:=o+M*(s.g-1)) rule
    (by unfold o; omega) (by unfold o; omega) (by omega)
  unfold o at lo hi
  obtain ⟨z,t,_,_⟩ := forward_near C kx (by omega)
  exact ⟨z,(spec _).mpr ⟨by omega,t⟩,by omega,by omega⟩

theorem nearby {z : Nat} (a : T.signal z) :
    ∃ x, T.site x ∧ z+s.δ ≤ x+2*s.R ∧ x ≤ z+s.δ+6*s.R := by
  by_cases h : T.caught (z+s.δ+s.R)
  · obtain ⟨t,c,wait⟩ := h
    unfold replaces at wait
    exact ⟨place s t,Or.inl ⟨t,c,rfl⟩,by unfold place; omega, by unfold place; omega⟩
  · exact ⟨z+s.δ+s.R,Or.inr ⟨⟨z,a,rfl⟩,h⟩,by omega,by omega⟩

theorem site (rule : Canonical s guide) (enough : Reach s C M L)
    (clear : NoPower s f guide M a (a+L))
    (full : a+L ≤ T.stop) (room : T.stop ≤ endCut)
    (spec : ∀ z, T.signal z ↔ active s C f endCut z) :
    ∃ x, T.line.site x ∧ a+8*s.δ ≤ x ∧ x+8*s.δ < a+L := by
  obtain ⟨z,hz,_,_⟩ := reached C rule enough clear full room spec
  obtain ⟨x,hx,_,_⟩ := nearby hz
  have := s.enough
  exact ⟨x,(T.detected _).mpr hx,by omega,by omega⟩

end Minima
end GSH.Sites
