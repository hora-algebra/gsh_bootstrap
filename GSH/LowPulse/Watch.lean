module

public import GSH.Stages.Assembly

@[expose] public section

/-!
Expose an unfiltered local reading and the ordered bits of
the actual concrete tags, without changing the staged code.
Only the first reading is needed after the stages are packed.
-/
set_option autoImplicit false
namespace GSH.LowPulse
open Stages Pack
variable {s k c : Nat} {δ : Int} {E : Fin s → Type} {h : Common E δ k}
    {i : Fin s} {D : Type} {d : Domain s δ} {p : Part}

structure Watch (m : Stages.Module h i D c d p) where
  pre : Vec p.I → Answer (Full E k i)
  showAt : p.T → Answer (Full E k i)
  len : Nat
  pos : 0<len
  code : p.T → Count.Bits len
  apart : ∀ {t u}, t≠u → 2*len≤9*Count.diff (code t) (code u)
  agree : ∀ {t x y}, m.L t x → m.R t y →
    pre (valSum x y)=showAt t
  cross : ∀ {t u x y z}, t≠u → m.L t x → m.R u y →
    (∀ j, Close (p.base.B j) δ (x j+y j) (z j)) →
      pre z=some (m.lab t,m.lab u)

noncomputable def watch (a : Physical h i D c d) : Watch a.issue where
  pre z := a.b.G.read (a.pre z)
  showAt := a.b.G.claim
  len := a.b.G.A.l
  pos := a.b.G.A.pos
  code := a.b.G.A.bits
  apart := a.b.G.A.apart
  agree := fun g r => (Signals.Layout.agree g.2.1 r.2.1).2.1
  cross := fun e g r z => Signals.Layout.cross e g.2.1 r.2.1
    (fun j => z (.inr (.inl j)))

structure Ready (E : Fin s → Type) (d : Demand s) (δ : Int) (k c : Nat) where
  tower : Tower E d δ k c
  watches : ∀ i, Watch (tower.stage i)

theorem ready {D : Demand s} (he : ∀ i, Listed (E i)) (hd : ∀ i h, Listed (D i h))
    (pδ : 0<δ) (k c : Nat) : Nonempty (Ready E D δ k c) := by
  obtain ⟨cyc⟩ := Cyclic.separated_exists (alphabet_listed he k) ((s:Int)*δ)
    (Int.mul_nonneg (Int.natCast_nonneg s) (Int.le_of_lt pδ))
  let h : Common E δ k := ⟨pδ,cyc⟩
  let Pair (i : Fin s) g q := Σ m : Stages.Module h i (D i g) c (zone h.pos i g) q, Watch m
  have build : ∀ i g, ∃ q, Nonempty (Pair i g q) := by
    intro i g
    obtain ⟨b⟩ := reader ((he i).prod (Listed.fin (20+15*k)))
      (annotation_listed h c he (hd i g)) k (zone h.pos i g)
    let a : Physical h i (D i g) c (zone h.pos i g) := ⟨b⟩
    exact ⟨a.part,⟨a.issue,watch a⟩⟩
  obtain ⟨a,ok⟩ := inductive_supply build
  let result := fun i => Classical.choice (ok i)
  exact ⟨⟨h,a,fun i => (result i).1⟩,fun i => (result i).2⟩

end GSH.LowPulse

