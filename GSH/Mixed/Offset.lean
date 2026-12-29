module

public import GSH.Mixed.BreakProbe

@[expose] public section

/-!
On syntactic histories the active output in the preceding
collar is unique. We compare its relative displacement, avoiding
any test of a choice on malformed histories.
-/
set_option autoImplicit false
namespace GSH.Mixed.Cold.Probe
open Geom Avoider
open scoped Classical
noncomputable section

variable {α M D V : Type} {g : RawScale}
variable {s : GSH.Sites.Scale} {T : Action α M V} {R : Raw α g} {L : Nat}

theorem guarded {p : Tape α M D g.d → Prop} (h : Observable p) :
    Probe (fun t _ => p t) := fun _ => Bilateral.joined h

theorem port_exists :
    Probe (fun t : Tape α M D g.d => fun b => Nonempty (Tape.Port t b)) := by
  apply (port (fun _ _ => True)).iff
  intro t b
  exact ⟨fun ⟨x,_⟩ => ⟨x⟩,fun ⟨x⟩ => ⟨x,trivial⟩⟩

theorem forced :
    Probe (fun t : Tape α M D g.d => fun b => ∃ a : Tape.Port t b, a.forced) :=
  port (fun k _ => k.right ∧ k.hard=false)

variable (T R) (w : Wide s g.d L)
variable (ha : Listed α) (hm : Listed M) (hd : Listed D)
include ha hm hd w

theorem offset (i : Nat) :
    Probe (fun t : Tape α M D g.d => fun b =>
      Tape.WellFormed L t ∧ Tape.adjust T R s t b + 10*g.d-b=i) := by
  have syn := guarded (syntax_regular (d:=g.d) ha hm hd L)
  have off := (observed (D:=D) T ha hm R).ordinary R (l:=100*s.R)
    (by have := w.facts;omega)
  have active := port (d:=g.d) (α:=α) (M:=M) (D:=D) (fun _ n => n=i)
  have other := ((cap g.d).two off (fun n k => 10*g.d-min n k=i))
  apply (syn.two (active.two (port_exists.two other (fun a b => ¬a ∧ b)) Or) And).iff

  intro t b
  by_cases syn : Tape.WellFormed L t
  · simp only [syn,true_and]
    by_cases ex : Nonempty (Tape.Port t b)
    · obtain ⟨a⟩ := ex
      constructor
      · rintro (⟨a,r⟩|⟨ne,_⟩)
        · rw [a.adjust_eq syn w.facts.2.2.2.1]; exact r
        exact (ne ⟨a⟩).elim
      · intro e
        exact .inl ⟨a,by rw [←a.adjust_eq syn w.facts.2.2.2.1 T R s]; exact e⟩
    have no : ¬ NearPort (fun _ n => n=i) t b := fun ⟨a,_⟩ => ex ⟨a⟩
    rw [or_iff_right no,and_iff_right ex,Tape.adjust,dite_eq_right ex]
    have := ordinary_small R (Tape.observed T R t) b (100*s.R)
    omega
  simp [syn]

theorem displaced (i : Nat) :
    Probe (fun t : Tape α M D g.d => fun b => Tape.WellFormed L t ∧
      Tape.broken T R s t b ∧ Tape.adjust T R s t b+10*g.d-b=i) :=
  ((offset T R w ha hm hd i).two (broken T R s ha hm) And).iff
    (fun _ _ => by simp [and_assoc,and_comm])

end
end GSH.Mixed.Cold.Probe
