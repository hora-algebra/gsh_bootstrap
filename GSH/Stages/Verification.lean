module

public import GSH.Stages.Priority

@[expose] public section

/-!
The right checks the active point, the passive vetoes and the reported
value against one plausible agreeing left. This is a unary predicate on
the right word. The lemma stable proves that the choice of plausible
left cannot change any tested result.
-/

set_option autoImplicit false
namespace GSH.Stages.Tower
open Pack
variable {s k c : Nat} {δ : Int} {E : Fin s → Type} {D : Demand s}
    (a : Tower E D δ k c)

def Allowed (t : a.T) (z : a.X) :=
  ∀ i, i≠t.1 → ¬(a.stage i).veto (a.ident i t) (a.point i z) (block z i)

def Checked (t : a.T) (z : a.X) :=
  a.point t.1 z=(a.stage t.1).ext t.2 ∧ a.Allowed t z ∧
    a.read z=a.claim t ∧ omits (a.fallback z) (a.label t)

def R (t : a.T) (y : a.X) :=
  (a.stage t.1).R t.2 (block y t.1) ∧
  a.h.cyc.right (a.label t) (a.total y) ∧
  (∀ j : Pos a.p, j.1 ≠ t.1 → Digit ((base a.p).B j) (y j)) ∧
  ∃ x, a.L t x ∧ a.Checked t (valSum x y)

variable {a} {t u : a.T} {x x' y z : a.X} {i : Fin s}

theorem passive (g : a.L t x) (y : a.X) (n : i≠t.1) :
    block (valSum x y) i=block y i := by
  funext j
  change x ⟨i,j⟩ + y ⟨i,j⟩=y ⟨i,j⟩
  rw [g.2.2 _ n,Int.zero_add]

theorem lb (g : a.L t x) (j : Pos a.p) : Signed ((base a.p).B j) (x j) := by
  rcases j with ⟨i,j⟩
  by_cases n : i=t.1
  · subst i
    exact (a.stage t.1).lb g.1 j
  · rw [g.2.2 _ n]
    exact basic_signed ⟨Int.le_refl _,(base a.p).pos _⟩

theorem rb (g : a.R t y) (j : Pos a.p) : Signed ((base a.p).B j) (y j) := by
  rcases j with ⟨i,j⟩
  by_cases n : i=t.1
  · subst i
    exact (a.stage t.1).rb g.1 j
  · exact basic_signed (g.2.2.1 _ n)

theorem good (g : a.L t x) (r : a.R t y) (j : Pos a.p) :
    Digit ((base a.p).B j) (x j+y j) := by
  rcases j with ⟨i,j⟩
  by_cases n : i=t.1
  · subst i
    exact ((a.stage t.1).agree g.1 r.1).1 j
  · rw [g.2.2 _ n, Int.zero_add]
    exact r.2.2.1 _ n

theorem stable (g : a.L t x) (g' : a.L t x') (r : a.R t y)
    (c : a.Checked t (valSum x' y)) :
    a.read (valSum x y)=a.read (valSum x' y) := by
  have common : a.total (valSum x y)=a.total (valSum x' y) := by
    rw [total_add,total_add,total_left g,total_left g']
  have entries : a.result (valSum x y)=a.result (valSum x' y) := by
    funext i
    unfold result
    rw [point_stable g g']
    by_cases n : i=t.1
    · subst i
      rw [c.1]
      exact congrArg elevate ((a.stage t.1).stable g.1 g'.1 r.1)
    · rw [passive g y n,passive g' y n]
  rw [read,read,entries,fallback,fallback,common]

theorem agree (g : a.L t x) (r : a.R t y) :
    (∀ j, Digit ((base a.p).B j) (x j+y j)) ∧
    a.read (valSum x y)=a.claim t ∧ omits (a.claim t) (a.label t) := by
  obtain ⟨x',g',c⟩ := r.2.2.2
  refine ⟨good g r,(stable g g' r c).trans c.2.2.1,?_⟩
  rw [←c.2.2.1]
  apply priority_omits c.2.2.2
  intro i
  by_cases e : i=t.1
  · subst i
    rw [result,c.1]
    exact present_at _ ((a.stage t.1).agree g'.1 r.1).2
  · exact absent_at e _ _

theorem silent (g : a.L t x) (r : a.R u y) (err : a.Near x y z)
    (n : i≠u.1) (f : i≠t.1) (diff : a.ident i u≠a.ident i t) :
    a.result z i=none := by
  obtain ⟨x',g',c⟩ := r.2.2.2
  have veto := c.2.1 i n
  rw [passive g' y n] at veto
  have off := err.at_passive g g' i (Ne.symm n)
  rw [role,ite_eq_right (Ne.symm f)] at off
  have close (j : (a.p i).I) :
      Close ((a.p i).base.B j) δ (block y i j) (block z i j) := by
    have h := err ⟨i,j⟩
    rw [g.2.2 _ f,Int.zero_add] at h
    exact h
  rw [result,(a.stage i).neither diff veto off close]
  rfl

theorem distinct_left (g : a.L t x) (r : a.R u y) (err : a.Near x y z)
    (n : t.1≠u.1) : a.result z t.1=none := by
  obtain ⟨x',g',c⟩ := r.2.2.2
  have veto := c.2.1 t.1 n
  rw [passive g' y n] at veto
  have off := err.at_passive g g' t.1 (Ne.symm n)
  rw [role,ite_eq_left rfl] at off
  have k := (a.stage t.1).only_left g.1 veto off (z:=block z t.1) (fun j => err ⟨_,j⟩)
  rw [result,k]
  rfl

theorem distinct_right (g : a.L t x) (r : a.R u y) (err : a.Near x y z)
    (n : t.1≠u.1) : a.result z u.1=none := by
  obtain ⟨x',g',c⟩ := r.2.2.2
  have off := err.at_active g g' u.1 rfl
  rw [role,ite_eq_right n,c.1] at off
  have close (j : (a.p u.1).I) :
      Close ((a.p u.1).base.B j) δ (block y u.1 j) (block z u.1 j) := by
    have h := err ⟨u.1,j⟩
    rw [g.2.2 _ (Ne.symm n),Int.zero_add] at h
    exact h
  rw [result,(a.stage u.1).only_right r.1 off close]
  rfl

end GSH.Stages.Tower
