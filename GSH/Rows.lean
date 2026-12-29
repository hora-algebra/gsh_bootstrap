module

public import GSH.Branch

@[expose] public section

/-!
Chapters 4.5 and 4.6. This file bounds actual sets of rows,
once the caps have been made simultaneous. Products inside a
periodic interval can be computed in coordinates from the cut.
At the transition to absolute coordinates we leave an entry free.
-/

set_option autoImplicit false
namespace GSH.Scan
open Trial

variable {M A : Type} {P : Process} {a b : Path} {h j n : Nat}

/-- One answer for the right list on an agreeing A trial. We keep
*every* step from j on. This supplies all additional comparison
bits at later levels for the selectors of Section 4.9. -/
def record (a : Path) (j n : Nat) (i : Nat) : Option Step :=
  if j < i ∧ i ≤ n then some (a i) else none

theorem agreement_bound (P : Process) (j n : Nat) :
    Small 4 (fun z => ∃ a, P.Run a j n ∧ record a j n=z) := by
  apply P.small_results
  intro a b f
  funext i
  unfold record
  split
  · next h => rw [f _ h.1 h.2]
  · rfl

/-- A list after the first source letter. 'h' is the source and 'r'
the first replayed level. One takes r=h on A and r=h+1 on P.
The letter at j may be free, to pass between the two coordinate
systems. For the case of no transition one may set j=n. -/
def row (P : Process) (h r j n : Nat)
    (E : Nat → Step → Step → A) (v : {i : Fin n // h < i.val} → A) : Prop :=
  ∃ a, (r < n → P.Run a r n) ∧
    ∀ i, r < i.val.val → i.val.val ≠ j →
      v i = E i.val.val (a i.val.val) (a (i.val.val+1))

/-- The number of possible suffixes is independent of the depth or
the lengths of the intervals being read. The two free letters can
be at r=h+1 and at j. -/
theorem row_bound (P : Process) (h r j n : Nat) (e : h ≤ r) (l : r ≤ h+1)
    (E : Nat → Step → Step → A) (xs : List A) (base : A) (all : ∀ x, x ∈ xs) :
    Small (4*(xs.length*xs.length)) (row P h r j n E) := by
  let I := {i : Fin n // h < i.val}
  let fetch (v : I → A) (p : Nat) :=
    if b : p < n ∧ h<p then v ⟨⟨p,b.1⟩,b.2⟩ else base
  have atVal (v : I → A) (i : I) : fetch v i.val.val = v i := by
    simp [fetch,i.val.isLt,i.property]
    rfl
  have t := Small.all xs all
  let X := fun (a : Path) (v : I → A) =>
    (r < n → P.Run a r n) ∧
      ∀ i : I, r < i.val.val → i.val.val ≠ j →
        v i = E i.val.val (a i.val.val) (a (i.val.val+1))
  let code := fun (a : Path) (v : I → A) => (a (r+1),fetch v r,fetch v j)
  let R := fun c v => ∃ a, X a v ∧ code a v=c
  apply ((P.band r).small_states.prod (t.prod t)).codes (R:=R)
  · rintro v ⟨a,k⟩
    by_cases u : r < n
    · exact ⟨code a v,⟨(k.1 u).start,trivial,trivial⟩,a,k,rfl⟩
    · obtain ⟨s,z⟩ := Band.reads_exists
        (B:=P.band r) (x:=(P.band r).low) ⟨Int.le_refl _,(P.band r).nonempty⟩
      let b := fun _ : Nat => s
      refine ⟨code b v,⟨⟨_,z⟩,trivial,trivial⟩,b,⟨fun w => (u w).elim,?_⟩,rfl⟩
      intro i a'
      have := i.val.isLt
      omega
  · rintro c v w _ _ _ ⟨a,p,f⟩ ⟨b,q,g⟩
    have d := f.trans g.symm
    simp only [code,Prod.mk.injEq] at d
    funext i
    by_cases ir : i.val.val=r
    · rw [← atVal v i,← atVal w i,ir,d.2.1]
    by_cases ij : i.val.val=j
    · rw [← atVal v i,← atVal w i,ij,d.2.2]
    have min := i.property
    have max := i.val.isLt
    have le : r < i.val.val := by omega
    have det := (p.1 (by omega)).det (q.1 (by omega)) d.1
    rw [p.2 i le ij,q.2 i le ij,det _ le (by omega),
      det (i.val.val+1) (by omega) (by omega)]

/-- Combine all simultaneous cap parts, all initial errors and
all fixed physical remainders. -/
theorem union_rows {L : Type} (l : List L) (P : L → Process)
    (h r j n : Nat) (e : h ≤ r) (u : r ≤ h+1)
    (E : L → Nat → Step → Step → A) (xs : List A) (base : A) (all : ∀ x, x ∈ xs) :
    Small (l.length*(4*(xs.length*xs.length)))
      (fun v => ∃ i ∈ l, row (P i) h r j n (E i) v) := by
  have b : Small l.length (fun i => i ∈ l) := ⟨l,Nat.le_refl _,fun _ h => h⟩
  exact b.indices (fun i _ => row_bound (P i) h r j n e u (E i) xs base all)

end GSH.Scan
