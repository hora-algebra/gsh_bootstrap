module

public import GSH.Scan

@[expose] public section

/-!
The set of stopping indices is fixed *before* choosing any trial.
At a stage with two possible answers the two values are independent
of the particular comparison. Ask whether the two answers induce
the same raw answer at the next stage.
-/

set_option autoImplicit false
namespace GSH.Scan
open Trial

/-- The first step of a replay may use any legitimate reference.
Later references come from the preceding raw answer. The offset form
is not needed, so 'next' can be any function of that answer. -/
structure Process where
  band : Nat → Band
  next : Nat → Int → Int

abbrev Path := Nat → Step

namespace Process
variable {P : Process} {j n k i : Nat} {a b : Path}

def Valid (P : Process) (a : Path) (j n : Nat) : Prop :=
  ∀ i, j ≤ i → i < n → (P.band i).Reads (P.next i (a i).raw) (a (i+1))

structure Run (P : Process) (a : Path) (j n : Nat) : Prop where
  start : ∃ x, (P.band j).Reads x (a (j+1))
  rest : P.Valid a (j+1) n

theorem Valid.run (h : P.Valid a 0 n) (e : j < n) : P.Run a j n :=
  ⟨⟨_,h j (Nat.zero_le _) e⟩,fun i _ => h i (Nat.zero_le _)⟩

theorem Run.reads (p : P.Run a j n) (l : j ≤ i) (u : i < n) :
    ∃ x, (P.band i).Reads x (a (i+1)) := by
  by_cases e : i=j
  · subst i; exact p.start
  · exact ⟨_,p.rest i (by omega) u⟩

theorem Run.converge (p : P.Run a j n) (q : P.Run b j n) {l : Nat}
    (le : j+1 ≤ l) (e : (a l).raw=(b l).raw) (v : l < i) (u : i ≤ n) :
    a i=b i := by
  induction i with
  | zero => omega
  | succ i ih =>
    have he : (a i).raw=(b i).raw := by
      by_cases w : i=l
      · exact w.symm ▸ e
      · exact congrArg Step.raw (ih (by omega) (by omega))
    have g := p.rest i (by omega) (by omega)
    rw [he] at g
    exact g.unique (q.rest i (by omega) (by omega))

/-- There exists a common value of the next raw answer across
all realizable consecutive steps, or no such pair is realizable.
We use the equivalent statement of pairwise equality. -/
def Merges (P : Process) (i : Nat) : Prop :=
  ∀ (x y : Int) (s t v w : Step), (P.band i).Reads x s → (P.band i).Reads y t →
    (P.band (i+1)).Reads (P.next (i+1) s.raw) v →
    (P.band (i+1)).Reads (P.next (i+1) t.raw) w → v.raw=w.raw

def stopping (P : Process) (n i : Nat) : Prop := i+1=n ∨ P.Merges i

theorem Run.merge_iff (p : P.Run a j n) (q : P.Run b j n)
    (l : j ≤ i) (u : i+1 < n) (d : (a (i+1)).raw ≠ (b (i+1)).raw) :
    P.stopping n i ↔ (a (i+2)).raw=(b (i+2)).raw := by
  obtain ⟨x,h⟩ := p.reads l (by omega)
  obtain ⟨y,g⟩ := q.reads l (by omega)
  have r := p.rest (i+1) (by omega) u
  have s := q.rest (i+1) (by omega) u
  constructor
  · rintro (e|e)
    · omega
    · exact e _ _ _ _ _ _ h g r s
  · intro e
    have fact (z : Int) (t v : Step) (a' : (P.band i).Reads z t)
        (b' : (P.band (i+1)).Reads (P.next (i+1) t.raw) v) :
        v.raw=(b (i+2)).raw := by
      rcases h.two g a' d with t|t
      · rw [t] at b'
        exact (congrArg Step.raw (b'.unique r)).trans e
      · rw [t] at b'
        exact congrArg Step.raw (b'.unique s)
    refine .inr ?_
    intro x y s t v w a' b' c' d'
    exact (fact x s v a' c').trans (fact y t w b' d').symm

variable (p : P.Run a j n) (q : P.Run b j n) (stop : Stop n (P.stopping n) j k)
    (d : (a (j+1)).raw ≠ (b (j+1)).raw)

include p q stop d in
theorem diverge (l : j ≤ i) (u : i ≤ k) (lt : i < n) :
    (a (i+1)).raw ≠ (b (i+1)).raw := by
  induction i with
  | zero =>
    have e : j=0 := by omega
    subst j
    exact d
  | succ i ih =>
    by_cases e : j=i+1
    · subst j; exact d
    have v := ih (by omega) (by omega) (by omega)
    exact fun z => stop.none i (by omega) (by omega)
      ((p.merge_iff q (by omega) lt v).mpr z)

include p q stop d in
theorem meet (lt : k+1 < n) : (a (k+2)).raw=(b (k+2)).raw := by
  have e := diverge p q stop d stop.fromStart (Nat.le_refl k) (by omega)
  exact (p.merge_iff q stop.fromStart lt e).mp
    (stop.endOrMem.resolve_left (by omega))

include p q in
theorem twin (l : j ≤ i) (lt : i < n) (d' : (a (i+1)).raw ≠ (b (i+1)).raw) :
    (a (i+1)).rep=(b (i+1)).rep ∧ (a (i+1)).bit ≠ (b (i+1)).bit := by
  obtain ⟨_,h⟩ := p.reads l lt
  obtain ⟨_,g⟩ := q.reads l lt
  exact h.diff g d'

end Process

variable {M : Type}

def edge (g : Int → Int → M) (a : Path) (i : Nat) : M × Bool :=
  (g (a i).rep (a (i+1)).rep,(a i).bit ^^ (a (i+1)).bit)

theorem flip_eq {v w x y : Bool} (a : v ≠ w) (b : x ≠ y) :
    (v ^^ x) = (w ^^ y) := by
  cases v <;> cases w <;> cases x <;> cases y <;> simp_all

namespace Process
variable {P : Process} {j n k i : Nat} {a b : Path}
    (p : P.Run a j n) (q : P.Run b j n)
    (stop : Stop n (P.stopping n) j k)
    (d : (a (j+1)).raw ≠ (b (j+1)).raw)

include p q stop d in
theorem edge_same (g : Int → Int → M) (l : j < i) (u : i ≤ k) (lt : i < n) :
    edge g a i=edge g b i := by
  obtain ⟨r,t⟩ := twin p q (i:=i) (by omega) lt (diverge p q stop d (by omega) u lt)
  obtain ⟨z,f⟩ := twin p q (i:=i-1) (by omega) (by omega)
    (diverge p q stop d (by omega) (by omega) (by omega))
  rw [Nat.sub_add_cancel (show 1 ≤ i by omega)] at z f
  unfold edge
  rw [r,z,flip_eq f t]

include p q stop in
theorem edge_outside (g : Int → Int → M) (l : j+1 < i) (lt : i < n)
    (e : i ≤ k ∨ k+2 < i) : edge g a i=edge g b i := by
  by_cases d : (a (j+1)).raw ≠ (b (j+1)).raw
  · rcases e with e|e
    · exact edge_same p q stop d g (by omega) e lt
    · have bnd := stop.fromStart
      have h := meet p q stop d (by omega)
      unfold edge
      rw [p.converge q (by omega) h (show k+2 < i by omega) (by omega),
          p.converge q (by omega) h (show k+2 < i+1 by omega) (by omega)]
  · have h := Classical.byContradiction fun ne => d ne
    unfold edge
    rw [p.converge q (by omega) h (show j+1 < i by omega) (by omega),
        p.converge q (by omega) h (show j+1 < i+1 by omega) (by omega)]

end Process
end GSH.Scan
