module

public import GSH.Mixed.ShiftGap

@[expose] public section

/-!
Transfer bounded-window calculations at arbitrary letter
coordinates. The length flag fixes truncation at the first gap.
-/
set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Avoider
open scoped Classical
noncomputable section
universe u v
variable {α M D A : Type} {d : Nat} {X : Sort u} {Y : Sort v}

namespace Probe
variable {f : Tape α M D d → Nat → X}
variable {g : Tape α M D d → Nat → Y}

theorem by_equal (p : Probe f)
    (h : ∀ t n u m, f t n=f u m → g t n=g u m) : Probe g :=
  fun j => (p j).by_equal (fun _ _ _ _ e => h _ _ _ _ e)

theorem iff {p q : Tape α M D d → Nat → Prop}
    (hp : Probe p) (e : ∀ t n, p t n ↔ q t n) : Probe q :=
  (funext fun t => funext fun n => propext (e t n)) ▸ hp

theorem cap (k : Nat) : Probe (fun (_ : Tape α M D d) n => min k n) := by
  apply (families (a:=fun (_ : Tape α M D d) n (i : Fin (k+1)) => i.val≤n)
      (Listed.fin _) (fun i => minimum i.val)).by_equal
  intro t n u m h
  have l := Iff.of_eq (congrFun h ⟨min k n,by omega⟩)
  have r := Iff.of_eq (congrFun h ⟨min k m,by omega⟩)
  simp only at l r
  omega

theorem somewhere {p : Tape α M D d → Nat → Nat → Prop} (k : Nat)
    (h : ∀ i, i≤k → Probe (fun t n => p t n i)) :
    Probe (fun t n => ∃ i, i≤k ∧ p t n i) := by
  apply ((families (a:=fun t n (i : Fin (k+1)) => p t n i.val)
    (Listed.fin _) (fun i => h i.val (by omega))).map (fun b => ∃ i, b i)).iff
  intro t n

  constructor
  · rintro ⟨i,m⟩; exact ⟨i.val,by omega,m⟩
  · rintro ⟨i,k,m⟩; exact ⟨⟨i,by omega⟩,m⟩

theorem localize {z : Tape α M D d → Nat → A} (p : Probe z)
    (l r : Nat)
    (h : ∀ t n u m, min l n=min l m →
      (∀ i, i<l+r → z t (n-l+i)=z u (m-l+i)) → g t n=g u m) :
    Probe g := by
  have w := families (a:=fun t n (i : Fin (l+r)) => z t (n-l+i.val))
    (Listed.fin _) (fun i => (p.add i.val).sub l)
  apply ((cap l).two w Prod.mk).by_equal
  intro t n u m e
  exact h t n u m (congrArg Prod.fst e)
    (fun i small => congrFun (congrArg Prod.snd e) ⟨i,small⟩)

end Probe

variable {l r n m : Nat} {f h : Nat → A}

theorem same_period (eq : min l n=min l m)
    (values : ∀ i, i<l+r → f (n-l+i)=h (m-l+i))
    (k : Nat) (p : GSH.Sites.Per f (n-l) (n+r) k) :
    GSH.Sites.Per h (m-l) (m+r) k := by
  intro j lo hi
  let i := j-(m-l)
  have a : i+(m-l)=j := by unfold i; omega
  rw [show (j+k)=m-l+(i+k) by omega,show j=m-l+i by omega,
    ←values _ (by omega),←values _ (by omega),←Nat.add_assoc]
  exact p _ (by omega) (by omega)

theorem same_marks {f h : Nat → Decorated α M} (eq : min l n=min l m)
    (values : ∀ i, i<l+r → f (n-l+i)=h (m-l+i))
    (p : Unmarked f (n-l) (n+r)) : Unmarked h (m-l) (m+r) := by
  intro j lo hi
  let i := j-(m-l)
  have a : i+(m-l)=j := by unfold i; omega
  rw [show j=m-l+i by omega,←values _ (by omega)]
  exact p _ (by omega) (by omega)

namespace Probe

theorem period {f : Tape α M D d → Nat → A} (p : Probe f) (l r k : Nat) :
    Probe (fun t n => GSH.Sites.Per (f t) (n-l) (n+r) k) :=
  p.localize _ _ (fun _ _ _ _ a b => propext ⟨same_period a b k,
    same_period a.symm (fun i y => (b i y).symm) k⟩)

theorem unmarked {f : Tape α M D d → Nat → Decorated α M} (p : Probe f) (l r : Nat) :
    Probe (fun t n => Unmarked (f t) (n-l) (n+r)) :=
  p.localize _ _ (fun _ _ _ _ a b => propext ⟨same_marks a b,
    same_marks a.symm (fun i y => (b i y).symm)⟩)

theorem clean {f : Tape α M D d → Nat → Decorated α M} (p : Probe f) (l r k : Nat) :
    Probe (fun t n => Clean (f t) (n-l) (n+r) k) :=
  ((p.unmarked l r).two (p.period l r k) And).iff
    (fun _ _ => ⟨fun a => ⟨a.1,a.2⟩,fun a => ⟨a.unmarked,a.period⟩⟩)

end Probe
end
end GSH.Mixed.Cold
