module

public import GSH.CountClock.Contact

@[expose] public section

/-! Upper-stage filtering preserves all real nonempty decisions. -/
set_option autoImplicit false
namespace GSH.CountClock
noncomputable section
open Classical Counter
variable {D E H X U : Type} {c : Nat}
    {n m u v w x y z q a b ξ η : Int}
variable {p : Plan E H X} {v₀ : Name D E H}
    {d : D} {e : E} {h : H} {j : X}

namespace Machine
variable (M : Machine p D U c)
    {t t' : M.T}
variable {M} {l l' w w' : M.Arm}

variable {s : M.Sender} {tgt : M.Receiver}

namespace Contact
variable (r : M.Contact n z s tgt)
include r


omit r in
theorem keepLeft (r : M.Contact n z (.long l) tgt) (u : M.low l.tag)
    (d : distinct (.long l) tgt) : Kept M.s n l.face.top tgt.face.top := by
  obtain ⟨d₀,e₀,h⟩ := u
  have left := Left.direct r.send d₀ e₀ h
  rw [r.equation]
  cases tgt with
  | short | extra =>
    obtain ⟨_,x,y⟩ := Receiver.blank r.receive rfl
    exact left.single (Receiver.bound r.receive) z x y
  | long w =>
    have right : M.Right w := r.receive
    rcases M.cases' w.tag with ⟨f,g,t⟩|⟨b,t⟩
    · have n : l.tag≠w.tag := by
        intro eq
        exact d l.tag rfl (by rw [eq];rfl)
      exact left.dual (right.direct f g t) z n
    · obtain ⟨x,y⟩ := (right.high b t).top
      exact left.single right.bound z (by change -1≤w.face.top;omega) y

omit r in
theorem keepRight (r : M.Contact n z s (.long w)) (u : M.low w.tag)
    (d : distinct s (.long w)) : Kept M.s n s.face.top w.face.top := by
  obtain ⟨d₀,e₀,h⟩ := u
  have right := Right.direct r.receive d₀ e₀ h
  cases s with
  | short x =>
    obtain ⟨b,e⟩ := (Sender.limit r.send).bound
    rw [r.equation]
    exact right.single b z (by rw [e];decide) (by rw [e];decide)
  | long l =>
    have left : M.Left l := r.send
    rcases M.cases' l.tag with f|⟨b,t⟩
    · exact r.keepLeft f d
    · have h := (left.high _ t).zero
      rw [r.equation]
      exact right.single left.bound z (by rw [h];decide) (by rw [h];decide)


theorem keep (d : distinct s tgt) (real : intended s tgt≠.blank) :
    Kept M.s n s.face.top tgt.face.top := by
  cases s with
  | short x =>
    cases tgt with
    | short | extra => exact (real rfl).elim
    | long w =>
      rcases M.cases' w.tag with low|⟨h,k⟩
      · exact r.keepRight low d
      · apply (real _).elim
        rw [intended,Receiver.inc,k];rfl
  | long l =>
    rcases M.cases' l.tag with low|⟨h,k⟩
    · exact r.keepLeft low d
    · cases tgt with
      | short | extra =>
        apply (real _).elim
        rw [intended,Sender.inc,k];rfl
      | long w =>
        rcases M.cases' w.tag with low|⟨g,v⟩
        · exact r.keepRight low d
        · apply (real _).elim
          rw [intended,Sender.inc,Receiver.inc,k,v];rfl

theorem reads (d : distinct s tgt) : M.table.read n=intended s tgt := by
  by_cases e : intended s tgt=.blank
  · exact (M.passive n ((r.raw d).trans e)).trans e.symm
  exact (M.active n (r.keep d e)).trans (r.raw d)

theorem soft (d : distinct s tgt) (relevant : M.table.read n≠.blank)
    (t : M.s.stage n<200) : s.face.top≤202 ∧ tgt.face.top≤202 :=
  (r.keep d ((r.reads d) ▸ relevant)).cap t

omit r in
theorem pair (r : M.Contact n z (.long l) (.long w)) (eq : l.tag=w.tag) :
    M.Pair l w := ⟨r.send,r.receive,eq⟩

theorem divide : distinct s tgt ∨
    ∃ l w, s=.long l ∧ tgt=.long w ∧ M.Pair l w := by
  cases s with
  | short => exact Or.inl (by intro i f;cases f)
  | long l =>
    cases tgt with
    | short | extra => exact Or.inl (by intro i _ f;cases f)
    | long w =>
      by_cases eq : l.tag=w.tag
      · exact Or.inr ⟨l,w,rfl,rfl,r.pair eq⟩
      · refine Or.inl ?_
        intro i f g
        exact eq (Option.some.inj (f.trans g.symm))


omit r in
theorem plain (r : M.Contact n z (.long l) (.long w))
    (a : M.shifted l.tag) (b : M.shifted w.tag)
    (q : M.plain w.tag=true) : M.table.read n=.blank := by
  obtain ⟨h,t⟩ := a
  obtain ⟨g,v⟩ := b
  by_cases e : l.tag=w.tag
  · rw [Machine.plain,v] at q
    exact (r.pair e).plain r.equation v q
  · have d : distinct (.long l) (.long w) :=
      fun i h₁ h₂ => e (Option.some.inj (h₁.trans h₂.symm))
    rw [r.reads d,intended,Sender.inc,Receiver.inc,t,v];rfl

end Contact
end Machine
end
end GSH.CountClock

