module

public import GSH.Stages.Produce

@[expose] public section

/-!
Sequential choice of all stages. Reading and checking clauses are not
fixed until after every stage has been chosen. At that time the concrete
tag numbers of earlier stages used by the later readers are final.
-/

set_option autoImplicit false
namespace GSH.Stages
open Pack
variable {s k c : Nat} {δ : Int} {E : Fin s → Type} {D : Demand s}

structure Tower (E : Fin s → Type) (D : Demand s) (δ : Int) (k c : Nat) where
  h : Common E δ k
  p : Parts s
  stage : ∀ i, Module h i (D i (past p i)) c (zone h.pos i (past p i)) (p i)

theorem tower (he : ∀ i, Listed (E i)) (hd : ∀ i h, Listed (D i h))
    (p : 0<δ) (k c : Nat) : Nonempty (Tower E D δ k c) := by
  obtain ⟨cyc⟩ := Cyclic.separated_exists (alphabet_listed he k) ((s:Int)*δ)
    (Int.mul_nonneg (Int.natCast_nonneg s) (Int.le_of_lt p))
  let h : Common E δ k := ⟨p,cyc⟩
  let P := fun (i : Fin s) g q => Nonempty (Module h i (D i g) c (zone h.pos i g) q)
  have build : ∀ i g, ∃ q, P i g q := by
    intro i g
    obtain ⟨b⟩ := reader ((he i).prod (Listed.fin (20+15*k)))
      (annotation_listed h c he (hd i g)) k (zone h.pos i g)
    let a : Physical h i (D i g) c (zone h.pos i g) := ⟨b⟩
    exact ⟨a.part,⟨a.issue⟩⟩
  obtain ⟨a,ok⟩ := inductive_supply build
  exact ⟨h,a,fun i => Classical.choice (ok i)⟩

namespace Tower
variable (a : Tower E D δ k c)
abbrev T := Tag a.p
abbrev X := Words a.p
abbrev Z (i : Fin s) := zone a.h.pos i (past a.p i)
def label (t : a.T) : Alphabet E k := ⟨t.1,(a.stage t.1).lab t.2⟩
def claim (t : a.T) := (a.stage t.1).claim t.2
def bin (t : a.T) := (a.stage t.1).bin t.2

def slot (i j : Fin s) : (a.p j).I :=
  if j<i then (a.stage j).address else (a.stage j).reserved

theorem n_value (i j : Fin s) :
    (a.Z i).n j = if j<i then (a.p j).count else bins s := by
  by_cases t : j<i <;> simp [Z,zone,past,t]

theorem size (i j : Fin s) : (a.p j).base.B (a.slot i j)=(a.Z i).mod j := by
  rw [Domain.mod,n_value]
  unfold slot
  split
  · exact (a.stage j).address_B
  · exact (a.stage j).reserved_B

def number (i : Fin s) (t : a.T) :=
  if t.1<i then ((a.p t.1).rank t.2).val else (a.bin t).val

theorem in_range (i : Fin s) (t : a.T) : a.number i t < (a.Z i).n t.1 := by
  rw [n_value]
  unfold number
  split
  · exact Fin.isLt _
  · exact Fin.isLt _

def ident (i : Fin s) (t : a.T) : (a.Z i).Id :=
  ⟨t.1,⟨a.number i t,a.in_range i t⟩⟩

def role (i : Fin s) (t : a.T) : Option (a.Z i).Id :=
  if t.1=i then none else some (a.ident i t)

variable {a} {i j : Fin s} {t u : a.T}

theorem ident_site (h : a.ident i t=a.ident i u) : t.1=u.1 :=
  congrArg (fun v : (a.Z i).Id => v.1) h

theorem ident_numbers (h : a.ident i t=a.ident i u) : a.number i t=a.number i u :=
  congrArg (fun x : (a.Z i).Id => x.2.val) h

theorem ident_earlier (h : a.ident i t=a.ident i u) (past : t.1 < i) : t=u := by
  have sites := ident_site h
  have rank := ident_numbers h
  rcases t with ⟨j,t⟩
  rcases u with ⟨r,u⟩
  change j=r at sites
  subst r
  change j<i at past
  simp only [number,past,↓reduceIte] at rank
  exact congrArg (Sigma.mk j) ((a.p j).inj t u (Fin.ext rank))

theorem ident_bin (h : a.ident i t=a.ident i u) : a.bin t=a.bin u := by
  by_cases ht : t.1<i
  · rw [ident_earlier h ht]
  have hu : ¬u.1<i := by rw [←ident_site h]; exact ht
  have n := ident_numbers h
  simp only [number,ht,hu,↓reduceIte] at n
  exact Fin.ext n

theorem different (h : t.1 ≠ u.1) (i : Fin s) : a.ident i t ≠ a.ident i u :=
  fun e => h (ident_site e)

theorem earlier (h : t ≠ u) (p : t.1<i) : a.ident i t ≠ a.ident i u :=
  fun e => h (ident_earlier e p)

end Tower
end GSH.Stages
