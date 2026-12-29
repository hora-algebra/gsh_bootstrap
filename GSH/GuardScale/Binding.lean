module

public import GSH.GuardScale.Strip
public import GSH.Pinning.Scalar

@[expose] public section

/-!
A binding records the interfaces of both high layers to the
guard. It need not expose any other aspect of the arithmetic
construction. It is realized definitionally by the prescribed
angular policy.
-/
set_option autoImplicit false
namespace GSH.GuardScale
noncomputable section
open Classical GuardBook Pack Pinning
variable {A P R E L : Type} {w : Schema A P R} {n k : Nat} {τ : Int}
    {G : Config E n τ} {B : Assembly G L k}


structure Binding (G : Config E n τ) (w : Schema A P R) where
  params : G.B → Params A P
  right : G.J → R
  record : G.C → w.C
  order : ∀ j, G.policy.order j=(w.block j).size
  laterL : ∀ j r e b x, (G.policy.ordinary j r e b).L x →
    ∃ l, (later (right e) (params b) r).Left w.toScale l ∧ (w.block j).enc l=x
  laterR : ∀ j r e b y, (G.policy.ordinary j r e b).R y →
    ∃ l, (later (right e) (params b) r).Right w.toScale l ∧ (w.block j).enc l=y
  firstL : ∀ j i e b c x, (G.policy.inner j i e b c).L x →
    ∃ l, (first (right e) (params b) i).Left w.toScale l ∧
      Pins (record c) l ∧ (w.block j).enc l=x
  firstR : ∀ j i e b c y, (G.policy.inner j i e b c).R y →
    ∃ l, (first (right e) (params b) i).Right w.toScale l ∧ (w.block j).enc l=y

namespace Binding
variable (H : Binding G w) (B : Assembly G L k)

abbrev Field (B : Assembly G L k) (A P R : Type) :=
  Window.Cell B.first A P R

def cmd (t : B.T) := H.params (B.recd t).parameter
def out (t : B.T) := H.right (B.proj t)
def memo (t : B.T) := H.record (B.recd t).summary

def key (t : B.T) : Key A P R B.first.T :=
  if h : t.1=Scaled.inner n then first (H.out B t) (H.cmd B t) (B.front t h)
  else later (H.out B t) (H.cmd B t) (B.typeOf t)

theorem output (t : B.T) : (H.key B t).right=H.out B t := by
  unfold key
  split
  · rfl
  · cases B.typeOf t <;> rfl

theorem readL {t : B.T} {x : Int} (u : (B.protection t).L x) :
    ∃ l, (H.key B t).Left w.toScale l ∧ (w.block B.first).enc l=x ∧
      (t.1=Scaled.inner n → Pins (H.memo B t) l) := by
  unfold Assembly.protection at u
  unfold key
  split <;> rename_i e
  · rw [dite_eq_left e] at u
    obtain ⟨l,a,b,q⟩ := H.firstL _ _ _ _ _ _ u
    exact ⟨l,a,q,fun _ => b⟩
  · rw [dite_eq_right e] at u
    obtain ⟨l,a,q⟩ := H.laterL _ _ _ _ _ u
    exact ⟨l,a,q,fun h => False.elim (e h)⟩

theorem readR {t : B.T} {x : Int} (u : (B.protection t).R x) :
    ∃ l, (H.key B t).Right w.toScale l ∧ (w.block B.first).enc l=x := by
  unfold Assembly.protection at u
  unfold key
  split <;> rename_i e
  · rw [dite_eq_left e] at u
    exact H.firstR _ _ _ _ _ _ u
  · rw [dite_eq_right e] at u
    exact H.laterR _ _ _ _ _ u

end Binding
end
end GSH.GuardScale

