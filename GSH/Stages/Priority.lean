module

public import GSH.Stages.Exposure

@[expose] public section

/-!
Priority and the sum of common digits. This part involves no properties
of the local testing digits or of the tag alphabet.
-/

set_option autoImplicit false
namespace GSH.Stages
variable {s k c : Nat} {δ : Int} {E : Fin s → Type} {D : Demand s}
    {A : Type}

def elevate {i : Fin s} (p : Answer (Full E k i)) : Answer (Alphabet E k) :=
  p.map fun t => (⟨i,t.1⟩,⟨i,t.2⟩)

theorem present_at {i : Fin s} {p : Answer (Full E k i)}
    (a : Full E k i) (n : omits p a) : omits (elevate p) ⟨i,a⟩ := by
  cases p with
  | none => simp [elevate,omits]
  | some t =>
    obtain ⟨b,c⟩ := t
    intro z
    constructor
    · intro e
      have eq := (Prod.mk.inj (Option.some.inj e)).1
      have f : b=a := eq_of_heq (Sigma.mk.inj eq).2
      exact (n c).1 (by rw [f])
    · intro e
      have eq := (Prod.mk.inj (Option.some.inj e)).2
      have f : c=a := eq_of_heq (Sigma.mk.inj eq).2
      exact (n b).2 (by rw [f])

theorem absent_at {i j : Fin s} (h : i≠j)
    (a : Full E k j) (p : Answer (Full E k i)) : omits (elevate p) ⟨j,a⟩ := by
  cases p with
  | none => simp [elevate,omits]
  | some t =>
    intro z
    constructor
    · exact fun g => h (Sigma.mk.inj (Prod.mk.inj (Option.some.inj g)).1).1
    · exact fun g => h (Sigma.mk.inj (Prod.mk.inj (Option.some.inj g)).2).1

def Latest (r : Fin s → Answer A) (i : Fin s) :=
  r i ≠ none ∧ ∀ j, i<j → r j=none

open Classical in
noncomputable def priority (r : Fin s → Answer A) (f : Answer A) :=
  if h : ∃ i, Latest r i then r h.choose else f

theorem top {r : Fin s → Answer A} (f : Answer A) {i : Fin s}
    (h : Latest r i) : priority r f = r i := by
  unfold priority
  split
  · next e =>
    have high := e.choose_spec
    have eq : e.choose=i := by
      have left : ¬e.choose<i := fun g => h.1 (high.2 _ g)
      have right : ¬i<e.choose := fun g => high.1 (h.2 _ g)
      omega
    rw [eq]
  · next no => exact False.elim (no ⟨_,h⟩)

theorem bottom {r : Fin s → Answer A} (f : Answer A)
    (h : ∀ j, r j=none) : priority r f=f := by
  unfold priority
  split
  · next e => exact False.elim (e.choose_spec.1 (h _))
  · rfl

theorem priority_omits {r : Fin s → Answer A} {f : Answer A} {a : A}
    (m : omits f a) (n : ∀ i, omits (r i) a) : omits (priority r f) a := by
  unfold priority
  split
  · exact n _
  · exact m

theorem sum_single (r : Fin s → Int) (i : Fin s) (h : ∀ j, j≠i → r j=0) :
    ((List.finRange s).map r).sum = r i := by
  have none (l : List (Fin s)) (n : i∉l) : (l.map r).sum=0 := by
    induction l with
    | nil => rfl
    | cons j l ih =>
      rw [List.map_cons,List.sum_cons,h j (by intro e; subst j; simp at n),
        ih (by intro t; exact n (by simp [t])),Int.zero_add]
  have one (l : List (Fin s)) (nd : l.Nodup) (m : i∈l) : (l.map r).sum=r i := by
    induction l with
    | nil => simp at m
    | cons j l ih =>
      rw [List.map_cons,List.sum_cons]
      obtain ⟨n,t⟩ := List.nodup_cons.mp nd
      by_cases e : j=i
      · subst j; rw [none l n,Int.add_zero]
      · rw [h j e,Int.zero_add,ih t ((List.mem_cons.mp m).resolve_left (Ne.symm e))]
  exact one _ (Count.fin_nd _) (Count.fin_mem _)

theorem sum_add (u v : Fin s → Int) (l : List (Fin s)) :
    (l.map (fun i => u i+v i)).sum=(l.map u).sum+(l.map v).sum := by
  induction l with
  | nil => simp
  | cons j l ih => simp only [List.map_cons,List.sum_cons,ih]; omega

theorem sum_close {u v : Fin s → Int} {m : Int} (h : ∀ i, Close m δ (u i) (v i))
    (l : List (Fin s)) :
    Close m (l.length*δ) (l.map u).sum (l.map v).sum := by
  induction l with
  | nil => simp only [List.length_nil,Int.ofNat_zero,Int.zero_mul]; exact Close.refl (by omega)
  | cons i l ih =>
    have a := (h i).add_right (l.map u).sum
    have b := ih.add_right (v i)
    rw [Int.add_comm (l.map u).sum,Int.add_comm (l.map v).sum] at b
    rw [List.length_cons,Int.natCast_succ,Int.add_mul,Int.one_mul,Int.add_comm _ δ]
    exact a.trans b

namespace Tower
variable (a : Tower E D δ k c)
def common (z : a.X) (i : Fin s) := block z i (a.stage i).common
def total (z : a.X) := ((List.finRange s).map (a.common z)).sum

noncomputable def fallback (z : a.X) := Cyclic.read a.h.cyc (a.total z)
def result (z : a.X) (i : Fin s) :=
  elevate (E:=E) (k:=k) (i:=i) ((a.stage i).read (a.point i z) (block z i))
noncomputable def read (z : a.X) := priority (a.result z) (a.fallback z)

variable {a} {t : a.T} {x y z : a.X}

theorem total_left (h : a.L t x) : a.total x=(a.stage t.1).anchor t.2 :=
  (sum_single (a.common x) t.1 (fun j n => h.2.2 ⟨j,_⟩ n)).trans
    ((a.stage t.1).common_L h.1)

theorem total_add (x y : a.X) :
    a.total (valSum x y) = a.total x+a.total y :=
  sum_add (a.common x) (a.common y) _

theorem total_close (h : a.Near x y z) :
    Close a.h.cyc.m ((s:Int)*δ) (a.total x+a.total y) (a.total z) := by
  have ok (i : Fin s) : Close a.h.cyc.m δ (a.common (valSum x y) i) (a.common z i) := by
    rw [←(a.stage i).common_B]
    exact h ⟨i,_⟩
  rw [←total_add]
  have v := sum_close ok (List.finRange s)
  rw [List.length_finRange] at v
  exact v

end Tower
end GSH.Stages
