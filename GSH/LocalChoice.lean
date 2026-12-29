module

public import GSH.Exceptions

@[expose] public section

/-!
The simultaneous choice for all agreeing ordinary A-trials.
The construction works for every admissible scan and every list
of prescribed centers or prefix selectors within the given budget.
-/

set_option autoImplicit false
namespace GSH.Scan
open Trial

variable {M V C : Type} {n j : Nat}

/-- All right-hand continuations in a winning agreement list are either
genuine, or can be checked by the one requested instruction. -/
def Wins (g : Int → Int → M) (P : Process) (a : Path)
    (l : List (Trial.Exception (M × Bool) n))
    (label : Tape (M × Bool) n → C)
    (correction apply : Tape (M × Bool) n → M × Bool → V)
    (c : C) (j : Nat) : Prop :=
  ∀ endAt b u z, Replay P g endAt a b j u z →
    (u=tape g a n ∧ z=last g endAt a n ∧ (a (j+1)).raw=(b (j+1)).raw ∧
      ∀ i, j < i → i < n → a (i+1)=b (i+1)) ∨
    ((∀ e ∈ l, ¬e.hits j u) ∧ label u=c ∧ ∀ t, correction u t=apply u t)

/-- The number of levels is chosen before fixing the bands, markers,
monoid products, origins, stopping set and the list of exceptions.
This formulation covers Sections 4.6, 4.8 and the prefix test of 4.9.
The alphabet and the budget are the only size inputs. -/
theorem local_choice (hm : Listed M) (hc : Listed C) (hv : Listed V)
    (init : C) (v0 : V) (r : Nat)
    (apply : ∀ n, V → V → Tape (M × Bool) n → M × Bool → V) :
    ∃ n, 4 ≤ n ∧ ∃ label : Tape (M × Bool) n → C,
      ∃ correction : Tape (M × Bool) n → M × Bool → V,
      ∀ (g : Int → Int → M) (P : Process) (a : Path), P.Valid a 0 n →
      ∀ (x y : V) (c : C) (l : List (Trial.Exception (M × Bool) n)) (f : List Nat),
        2*l.length + f.length ≤ r →
        ∃ j, j+4 < n ∧ j ∉ f ∧ Wins g P a l label correction (apply n x y) c j := by
  have hb : Listed Bool := ⟨[false,true],fun b => by cases b <;> simp⟩
  obtain ⟨n,le,label,cor,h⟩ := trial_table (hm.prod hb) hc hv init v0 r apply
  refine ⟨n,le,label,cor,?_⟩
  intro g P a run x y c l f p
  let v := tape g a n
  let lost := Trial.Exception.exclusions v l ++ f
  have few : lost.length ≤ r := by simpa [lost,Trial.Exception.length] using p
  obtain ⟨j,k,lt,ok,s,d⟩ := h v (P.stopping n) x y c lost few
  refine ⟨j,lt,fun h => ok (List.mem_append.mpr (.inr h)),?_⟩
  intro endAt b u z e
  rcases Replay.classification run lt e s with g|g
  · exact .inl g
  · refine .inr ⟨?_,d _ g⟩
    exact fun e he w => ok (List.mem_append.mpr
      (.inl (Trial.Exception.excluded g w he)))

end GSH.Scan
