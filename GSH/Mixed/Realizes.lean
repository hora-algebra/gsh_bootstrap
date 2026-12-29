module

public import GSH.Mixed.Link

@[expose] public section

/-!
Unbounded histories, including chains of unrelated adjacent
zero-width ports. Induction is on the remaining ordered
symbols, not on a count horizon or only on the visible letters.
-/
set_option autoImplicit false
namespace GSH.Mixed.Hot.Link
open GSH.Pay GSH.Avoider GSH.Mixed.Cold
open scoped Classical
noncomputable section

variable {α M V D P U I K J : Type} {d : Nat}
variable {q : Inquiry (Geom.Symbol α M D d) J V} {c : q.Reader}
variable {F : Rules α M D P U I K V d} {T : Action α M V} {H : Interface c P}
variable (L : Link F T H)

theorem realizes (test : q.Tests) (laws : Laws T)
    {r : Cursor K (State α M D P U d)} {p : Geom.Tape α M D d}
    (here : L.seen r p) (x : V) :
    (F.engine T).result T r x=(H.walk T (c.C.act p,x) r.state.unread).2 := by
  have valid := F.valid laws
  let s := r.state
  let a := r.tape
  change L.seen ⟨s,a⟩ p at here
  change (F.engine T).result T ⟨s,a⟩ x=(H.walk T (c.C.act p,x) s.unread).2
  cases choice : F.localChoice s a with
  | some z =>
    obtain ⟨i,v⟩ := z
    have t := F.payment T choice
    have e := congrArg Exit.after t
    obtain ⟨u,y,z⟩ := L.afterPay test laws here choice x
    rw [valid.later (d:=F.issue T s i v) e,realizes test laws y,t]
    exact congrArg Prod.snd z.symm
  | none =>
    have t := F.idle T choice
    by_cases clear : Geom.Tape.seals s.unread=0
    · have e : ((F.engine T).turn ⟨s,a⟩).after=none := by
        rw [t,Rules.fallback,ite_eq_left clear]
      rw [Engine.result]
      simp only [e]
      rw [t]
      exact (L.afterNone test laws here choice clear x).symm
    · have e : ((F.engine T).turn ⟨s,a⟩).after=some (F.continuation s) := by
        rw [t,Rules.fallback,ite_eq_right clear]
      obtain ⟨u,y,z⟩ := L.afterHard test laws here (Nat.pos_of_ne_zero clear) (L.idle here choice) x
      rw [valid.later e,realizes test laws y,t]
      exact congrArg Prod.snd z.symm
termination_by (F.engine T).grade r.state
decreasing_by all_goals exact (valid.advance e).1

end
end GSH.Mixed.Hot.Link
