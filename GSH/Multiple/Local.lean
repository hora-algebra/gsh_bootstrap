module

public import GSH.Multiple.Choose
public import GSH.Stages.Assembly

@[expose] public section

/-! The two tests survive the strengthening of the left side. -/
set_option autoImplicit false
namespace GSH.Multiple
open Pack Stages

variable {s k c : Nat} {δ : Int} {E : Fin s → Type} {h : Common E δ k}
    {i : Fin s} {D : Type} {d : Domain s δ}

structure Dual (h : Common E δ k) (i : Fin s) (D : Type) (c : Nat)
    (d : Domain s δ) (p : Part) extends Module h i D c d p where
  trace : Bool → Vec p.I → Full E k i → Prop
  bound : ∀ w z, Mix.Small (trace w z) 4
  covered : ∀ {t u x y z}, t≠u → L t x → R u y →
    (∀ j, Close (p.base.B j) (narrow δ) (x j+y j) (z j)) →
      trace false z (lab u)
  nested : ∀ {x z a}, (∀ j, Close (p.base.B j) (narrow δ) (x j) (z j)) →
    trace false x a → trace true z a
  same : ∀ {t x x' y}, L t x → L t x' → R t y → ∀ w,
    trace w (valSum x y)=trace w (valSum x' y)

noncomputable def dual (a : Physical h i D c d) (b : Both a.b.G) :
    Dual h i D c d a.part where
  toModule := a.dualIssue b
  trace := fun w z => Tests.heavy a.b.G w (a.pre z)
  bound := fun w z => Tests.bounded a.b.G w (a.pre z)
  covered := fun n l r e => Tests.detect n l.1.2.1 r.2.1 (fun j => e (.inr (.inl j)))
  nested := fun e => Tests.inclusion (fun j => e (.inr (.inl j)))
  same := fun x x' y w => b.stable x.1.2.1 x.2 x'.1.2.1 x'.2 y.2.1 w

structure Built (E : Fin s → Type) (D : Demand s) (δ : Int) (k c : Nat) where
  h : Common E δ k
  p : Parts s
  stage : ∀ i, Dual h i (D i (past p i)) c (zone h.pos i (past p i)) (p i)

variable {D : Demand s}

def Built.tower (a : Built E D δ k c) : Tower E D δ k c :=
  ⟨a.h,a.p,fun i => (a.stage i).toModule⟩

theorem build (he : ∀ i, Listed (E i)) (hd : ∀ i h, Listed (D i h))
    (p : 0<δ) (k c : Nat) : Nonempty (Built E D δ k c) := by
  obtain ⟨cyc⟩ := Cyclic.separated_exists (alphabet_listed he k) ((s:Int)*δ)
    (Int.mul_nonneg (Int.natCast_nonneg s) (Int.le_of_lt p))
  let h : Common E δ k := ⟨p,cyc⟩
  let P := fun (i : Fin s) g q => Nonempty (Dual h i (D i g) c (zone h.pos i g) q)
  have choose : ∀ i g, ∃ q, P i g q := by
    intro i g
    obtain ⟨b,⟨both⟩⟩ := both_reader ((he i).prod (Listed.fin (20+15*k)))
      (annotation_listed h c he (hd i g)) k (zone h.pos i g)
    let a : Physical h i (D i g) c (zone h.pos i g) := ⟨b⟩
    exact ⟨a.part,⟨dual a both⟩⟩
  obtain ⟨a,ok⟩ := inductive_supply choose
  exact ⟨h,a,fun i => Classical.choice (ok i)⟩

end GSH.Multiple
