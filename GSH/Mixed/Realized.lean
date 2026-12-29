module

public import GSH.Mixed.Tied

@[expose] public section

/-!
Chapter 27 link built from the agenda. After a hard reset
the witness may carry unresolved applications. No well-formed
input history, or suffix beyond that hard contact, is bounded
in length.
-/
set_option autoImplicit false
namespace GSH.Mixed.Hot.Agenda
open GSH.Pay GSH.Control GSH.Beacon PacketSpec Avoider Cold
open scoped Classical
noncomputable section
variable {α M D K U V J P : Type} {d L : Nat} {p : Param} {T : Action α M V}
variable (G : Agenda T p D K U J d)
variable {s : Task α M D P U d} {a : Tape K}
variable {t x y : Geom.Tape α M D d}

theorem used (t x : Geom.Tape α M D d) :
    ∃ w, t=w++(G.round.seat t x).2 := by
  induction t using Round.snoc generalizing x with
  | nil => exact ⟨[],rfl⟩
  | append_singleton t b ih =>
    obtain ⟨w,k⟩ := ih (b::x)
    simp only [Round.seat] at k ⊢
    rw [Round.scan_one]
    simp only [Round.tick]
    split
    · exact ⟨w,by rw [←List.append_assoc,←k]⟩
    · exact ⟨_,by rw [List.append_nil]⟩

theorem recovered (m : TaskSeat α M D P U K d) (h : History L x)
    (r : m.state.origin=.inr x) (e : Geom.Tape.WellFormed L m.state.unread) :
    G.Tied L m x (G.round.seat x m.state.front.bare) := by
  refine ⟨h.extend (Wire.front_segment e),G.current_sound _ _ r,G.resumed _ _ r,?_⟩
  have a := h.2
  obtain ⟨w,k⟩ := G.used x m.state.front.bare
  have b := congrArg Geom.Tape.seals k
  rw [a,Geom.Tape.seals_append] at b

  unfold opened
  rw [r]
  exact Nat.eq_zero_of_le_zero (show Geom.Tape.seals (G.round.seat x m.state.front.bare).2≤0 from
    by omega)

variable {c : (G.round.query (Segment L)).Reader} (H : Handoff L c P)

def realize : Platform (G.desk H.witness) T H.gate where
  rep := G.Tied L
  valid := fun _ _ _ _ h => h.1
  reads := by
    intro s a w r h
    rw [←h.2.2.1]
    exact G.reads _ h.2.1
  receive := fun _ _ _ _ _ _ h k o => G.continued _ h k o
  bare := fun _ _ _ _ h e => G.empty _ h e
  width := L
  restore := by
    intro i k z r _
    exact ⟨_,H.reinstated i k z r,fun _ e => G.recovered _ (H.history i k z r) rfl e⟩

def transfer := (G.realize H).link

theorem admitted (e : Geom.Tape.WellFormed L s.unread) (h : History L x)
    (r : s.origin=.inr x) : (G.transfer H).seen ⟨s,a⟩ x :=
  ⟨G.recovered _ h r e,e.split.2⟩

end
end GSH.Mixed.Hot.Agenda

