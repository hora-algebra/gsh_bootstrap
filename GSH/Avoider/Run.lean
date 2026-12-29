module

public import GSH.Avoider.Commands

@[expose] public section

/-!
The actual (nonvirtual) deterministic orbit. There is no restriction
on the initial history or incoming scalar.
-/
set_option autoImplicit false
namespace GSH.Avoider.Chart
open scoped Classical
noncomputable section
variable {α M V : Type} {d : Scale} (C : Chart d M V)
  (T : Action α M V) {P Q F : Probe V} {a b n q : Nat}

def leap (P : Probe V) : Probe V :=
  if h : ∃ q, C.jump P q then C.pay T P (Classical.choose h) else C.regular T P

theorem paid (h : C.jump P q) : C.leap T P=C.pay T P q := by
  have ex : ∃ q, C.jump P q := ⟨q,h⟩
  rw [leap,dite_eq_left ex,C.only (Classical.choose_spec ex) h]

theorem usual (h : ∀ q, ¬C.jump P q) : C.leap T P=C.regular T P := by
  rw [leap,dite_eq_right (by rintro ⟨q,t⟩; exact h _ t)]

theorem alternatives (P : Probe V) :
    (∃ q, C.jump P q ∧ C.leap T P=C.pay T P q) ∨
      ((∀ q, ¬C.jump P q) ∧ C.leap T P=C.regular T P) := by
  by_cases present : ∃ q, C.jump P q
  · obtain ⟨q,h⟩ := present
    exact Or.inl ⟨_,h,C.paid T h⟩
  have no : ∀ q, ¬C.jump P q := fun _ h => present ⟨_,h⟩
  exact Or.inr ⟨no,C.usual T no⟩

inductive Reach (C : Chart d M V) (T : Action α M V) : Probe V → Probe V → Prop
  | same (P : Probe V) : Reach C T P P
  | more {P Q : Probe V} : Reach C T (C.leap T P) Q → Reach C T P Q

variable {C T} in
theorem Reach.trans (left : C.Reach T P Q) (right : C.Reach T Q F) : C.Reach T P F := by
  induction left with
  | same => exact right
  | more _ ih => exact .more (ih right)

theorem stepReach (P : Probe V) : C.Reach T P (C.leap T P) := .more (.same _)

theorem jumpReach (h : C.jump P q) : C.Reach T P (C.pay T P q) :=
  C.paid T h ▸ C.stepReach T P

theorem regularReach (h : ∀ q, ¬C.jump P q) : C.Reach T P (C.regular T P) :=
  C.usual T h ▸ C.stepReach T P

theorem walkReach (clean : ∀ a, a<n → ∀ q, ¬C.jump (C.walk T P a) q) :
    C.Reach T P (C.walk T P n) := by
  induction n with
  | zero => exact .same _
  | succ n ih =>
    exact (ih (fun a k => clean a (by omega))).trans (C.regularReach T (clean n (by omega)))

namespace Valid
variable {C} (ok : C.Valid)
include ok

theorem movement (site : C.site P.pos) :
    C.site (C.leap T P).pos ∧ P.pos<(C.leap T P).pos ∧
      (C.leap T P).pos<P.pos+d.L/10 ∧ C.cost (C.leap T P).pos≤C.cost P.pos+112*d.G := by
  have := d.scale
  rcases C.alternatives T P with ⟨q,h,eq⟩|⟨_,eq⟩
  · rw [eq]
    have ⟨pt,_,size,step,near⟩ := ok.jumping site h
    change C.site q ∧ P.pos<q ∧ q<P.pos+d.L/10 ∧ C.cost q≤C.cost P.pos+112*d.G
    exact ⟨pt,by omega,near,by omega⟩
  rw [eq]
  obtain ⟨pt,_,_,bound⟩ := ok.forward site
  exact ⟨pt,ok.progress site,ok.close (y:=C.next P.pos) (by omega),by change C.cost (C.next P.pos)≤_; omega⟩

theorem leap_site (site : C.site P.pos) : C.site (C.leap T P).pos :=
  (ok.movement T site).1

theorem advances (site : C.site P.pos) : P.pos<(C.leap T P).pos :=
  (ok.movement T site).2.1

theorem bounded (site : C.site P.pos) : (C.leap T P).pos<P.pos+d.L/10 :=
  (ok.movement T site).2.2.1

variable {T}
theorem reached_site (site : C.site P.pos) (path : C.Reach T P Q) : C.site Q.pos := by
  induction path with
  | same => exact site
  | more _ ih => exact ih (ok.leap_site T site)

theorem ordered_reach (site : C.site P.pos) (path : C.Reach T P Q) : P.pos≤Q.pos := by
  induction path with
  | same => exact Nat.le_refl _
  | more _ ih => exact Nat.le_trans (Nat.le_of_lt (ok.advances T site)) (ih (ok.leap_site T site))

theorem suffix (site : C.site P.pos) (left : C.Reach T P Q) (right : C.Reach T P F)
    (ord : Q.pos≤F.pos) : C.Reach T Q F := by
  induction left with
  | same => exact right
  | @more P Q first ih =>
    cases right with
    | same =>
      have := ok.ordered_reach (ok.leap_site T site) first
      have := ok.advances T site
      omega
    | more a =>
      exact ih (ok.leap_site T site) a ord

theorem nextReach (site : C.site P.pos) (left : C.Reach T P Q)
    (right : C.Reach T P F) (ord : Q.pos<F.pos) : C.Reach T (C.leap T Q) F := by
  cases ok.suffix site left right (Nat.le_of_lt ord) with
  | same => omega
  | more a => exact a

theorem atSame (site : C.site P.pos) (path : C.Reach T P Q) (eq : P.pos=Q.pos) : P=Q := by
  cases path with
  | same => rfl
  | more head =>
    have := ok.ordered_reach (ok.leap_site T site) head
    have := ok.advances T site
    omega

theorem determined (site : C.site P.pos) (left : C.Reach T P Q) (right : C.Reach T P F)
    (eq : Q.pos=F.pos) : Q=F :=
  ok.atSame (ok.reached_site site left) (ok.suffix site left right (Nat.le_of_eq eq)) eq

variable (T)
theorem pass_raw {P : Probe V} (site : C.site P.pos) (before : P.pos≤q) :
    ∃ Q, C.Reach T P Q ∧ q≤Q.pos ∧ Q.pos<q+d.L/10 := by
  by_cases now : P.pos=q
  · exact ⟨P,.same _,by omega,by have := d.reserve; omega⟩
  have go : P.pos<q := by omega
  by_cases ready : q≤(C.leap T P).pos
  · exact ⟨_,C.stepReach T P,ready,by have := ok.bounded T site; omega⟩
  obtain ⟨Q,path,after,near⟩ := pass_raw (ok.leap_site T site) (by omega)
  exact ⟨Q,.more path,after,near⟩
termination_by q-P.pos
decreasing_by have := ok.advances T site; omega

end Valid
end
end GSH.Avoider.Chart
