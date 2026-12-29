module

public import GSH.Replay
public import GSH.Small

@[expose] public section

/-!
Reading a varying reference does not cost an unbounded branch.
Two bits suffice even when both the next raw answer and the
current representative have to be remembered.
-/

set_option autoImplicit false
namespace GSH.Scan
namespace Band

variable {B : Band} {x y : Int} {s u : Step}

theorem Reads.nonpast (h : B.Reads x s) (e : s.bit=false) : s.rep=s.raw := by
  by_cases m : ∃ t, B.Close x t
  · obtain ⟨t,v⟩ := m
    obtain ⟨r,p⟩ := h.near t v
    have z : x ≤ t := by
      rw [e] at p
      have : ¬ t<x := of_decide_eq_false p.symm
      omega
    have a := h.first.least t z v.2.2
    have b := h.first.lower
    have y := v.1
    have w := v.2.1
    have i := h.ref.2
    have c := B.room
    have v' : B.Close x s.raw := ⟨by omega,by omega,h.first.real (by omega)⟩
    exact r.trans (close_unique h.ref h.ref v v')
  · exact (h.far (fun _ p => m ⟨_,p⟩)).1

theorem Reads.rep_near (h : B.Reads x s) (e : s.bit=true) : B.Close x s.rep := by
  by_cases m : ∃ t, B.Close x t
  · obtain ⟨t,v⟩ := m
    exact (h.near _ v).1.symm ▸ v
  · have z := (h.far (fun _ p => m ⟨_,p⟩)).2
    simp [e] at z

theorem Reads.state (h : B.Reads x s) (k : B.Reads y u)
    (r : s.raw=u.raw) (b : s.bit=u.bit) : s=u := by
  have eq : s.rep=u.rep := by
    cases e : s.bit with
    | false =>
      rw [h.nonpast e,k.nonpast (b.symm.trans e)]
      exact r
    | true =>
      exact close_unique h.ref k.ref (h.rep_near e) (k.rep_near (b.symm.trans e))
  cases s; cases u; simp_all

/-- This holds over all references in the band at once. -/
theorem small_states (B : Band) : Small 4 (fun s => ∃ x, B.Reads x s) := by
  obtain ⟨s,h⟩ := reads_exists (B:=B) (x:=B.low) ⟨Int.le_refl _,B.nonempty⟩
  let encode (t : Step) := (decide (t.raw=s.raw),t.bit)
  apply (Small.prod Small.bool Small.bool).codes (R:=fun c t => encode t=c)
    (fun t _ => ⟨_,⟨trivial,trivial⟩,rfl⟩)
  rintro c u v _ ⟨x,p⟩ ⟨y,q⟩ a b
  have e := a.trans b.symm
  simp only [encode,Prod.mk.injEq,decide_eq_decide] at e
  refine p.state q ?_ e.2
  by_cases i : u.raw=s.raw
  · exact i.trans (e.1.mp i).symm
  · rcases h.two p q (Ne.symm i) with r|r
    · exact (i (e.1.mpr r)).elim
    · exact r.symm

end Band

namespace Process
variable {P : Process} {j n : Nat} {a b : Path}

/-- P can also contain constant reference functions where the
coordinate system changes inside a certified periodic interval. -/
theorem Run.det (p : P.Run a j n) (q : P.Run b j n) (e : a (j+1) = b (j+1))
    (i : Nat) (l : j < i) (u : i ≤ n) : a i=b i := by
  by_cases f : i=j+1
  · rw [f,e]
  exact p.converge q (Nat.le_refl _) (congrArg Step.raw e) (by omega) u

theorem small_results {Z : Type} (P : Process) (j n : Nat) (F : Path → Z)
    (d : ∀ a b, (∀ i, j < i → i ≤ n → a i=b i) → F a=F b) :
    Small 4 (fun z => ∃ a, P.Run a j n ∧ F a=z) := by
  apply (P.band j).small_states.codes (R:=fun s z =>
      ∃ a, P.Run a j n ∧ a (j+1)=s ∧ F a=z)
  · rintro z ⟨a,p,rfl⟩
    exact ⟨_,p.start,a,p,rfl,rfl⟩
  · rintro s x y _ _ _ ⟨a,p,e,rfl⟩ ⟨b,q,f,rfl⟩
    exact d a b (p.det q (e.trans f.symm))

end Process
end GSH.Scan
