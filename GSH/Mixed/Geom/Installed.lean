module

public import GSH.Mixed.Geom.Causal

@[expose] public section

/-! Full retained geometry of a designated frame. This uses the
actual entire interior, not just its admission lower bound. -/
set_option autoImplicit false
namespace GSH.Mixed.Geom
open GSH.Avoider
open scoped Classical
noncomputable section

variable {α M V D : Type} {L d : Nat} {g : RawScale} {T : Action α M V}
  {R : Raw α g} {s : GSH.Sites.Scale} {C : Code α M}
  {A : Timeline T R s C L D} {x b c z i p q : Nat}

namespace Tape
variable {w u v : Tape α M D d} {f : Frame α M D d}

def headAt (u : Tape α M D d) := (letters u).length

def endAt (u : Tape α M D d) (f : Frame α M D d) := headAt u + f.writing.length

def atCenter (u : Tape α M D d) (f : Frame α M D d) (v : Tape α M D d) :=
  locate (endAt u f) f.endTrim v

theorem finish_here (eq : w=u++f.emit++v) :
    Finished w (endAt u f) f.kind f.endTrim f.payload v := by
  subst w
  have h := (f.finished.prepend u).append v
  rw [List.nil_append] at h
  simpa only [endAt,headAt,Int.natCast_add,width] using h

theorem before_end (eq : w=u++f.emit++v)
    (lo : headAt u < i) (hi : i < endAt u f) : ¬ Active w i := by
  subst w
  rintro ⟨k,j,y,r,h,_⟩
  unfold endAt headAt at hi
  unfold headAt at lo
  rcases h.split with ⟨_,q,_⟩|q
  · rcases q.split with ⟨_,e,_⟩|e
    · have := e.bounds
      unfold width at this
      omega
    · have := e.emit.1
      unfold width at this
      omega
  · have := q.bounds.1
    rw [width_append,Frame.width_emit] at this
    unfold width at this
    omega

theorem active_letter (eq : w=u++f.emit++v) (valid : f.Admissible L)
    (active : f.kind ≠ .passive) (T : Action α M V) (a : α) (lo : headAt u < i)
    (hi : i < endAt u f) : signal T a w i =
      (GSH.High.line a f.writing ((i-headAt u:Nat):Int),none) := by
  rw [signal_ext (before_end eq lo hi),eq]
  exact base_frame valid active lo hi

theorem full_clean (eq : w=u++f.emit++v) (valid : f.Admissible L)
    (active : f.kind ≠ .passive) (T : Action α M V) (a : α) :
    Clean (signal T a w) (headAt u+1) (endAt u f) f.q.val := by
  constructor
  · intro i lo hi
    rw [active_letter eq valid active T a lo hi]
  · intro i lo hi
    rw [active_letter eq valid active T a (by omega) hi,
      active_letter eq valid active T a lo (by omega),
      show i+f.q.val-headAt u=(i-headAt u)+f.q.val by omega]
    unfold endAt at hi
    exact congrArg (fun w => (w,none)) (valid.periodic a _ (Nat.zero_le _) (by omega))

theorem center_bounds (u : Tape α M D d) (f : Frame α M D d) (v : Tape α M D d) :
    endAt u f ≤ atCenter u f v ∧ atCenter u f v ≤ endAt u f+3*d := by
  have := f.endTrim.isLt
  unfold atCenter locate
  omega
end Tape

open Tape
variable {u v : Tape α M D g.d} {f : Frame α M D g.d}

structure Installed (A : Timeline T R s C L D) (u : Tape α M D g.d) (f : Frame α M D g.d)
    (v : Tape α M D g.d) : Prop where
  text : A.text=u++f.emit++v
  active : f.kind ≠ .passive
  valid : f.Admissible L

namespace Installed
variable (h : Installed A u f v)
include h

theorem output : Finished A.text (endAt u f) f.kind f.endTrim f.payload v :=
  finish_here h.text

theorem wide : headAt u+L ≤ endAt u f :=
  Nat.add_le_add_left (h.valid.pure h.active).1 _

theorem center : A.chart.center (atCenter u f v) :=
  h.output.member_center h.active A.syntax_ok A.space T R

theorem compulsory : A.chart.compulsory (atCenter u f v) ↔ f.kind.right ∧ f.kind.hard=false :=
  h.output.forced_iff h.active A.syntax_ok A.space T R

theorem pure : Clean A.observed (headAt u+1) (endAt u f) f.q.val :=
  full_clean h.text h.valid h.active T R.letter

theorem failure :
    ∃ b, endAt u f ≤ b ∧ b ≤ endAt u f+10*g.d ∧ broken T R s A.text b ∧
      Clean A.observed (headAt u+1) b f.q.val ∧ A.observed b ≠ A.observed (b-f.q.val) := by
  have space := A.space.facts
  have size := h.wide
  have small := Nat.le_of_lt_succ f.q.isLt
  have start := h.output.active h.active
  have miss : ¬ Clean A.observed (headAt u+1) (endAt u f+10*g.d+1) f.q.val := by
    have e : headAt u+1=endAt u f - (endAt u f - (headAt u+1)) := by omega
    rw [e]
    exact start.no_continuation (by omega) h.valid.positive small
  obtain ⟨b,lo,hi,c,fail⟩ :=
    Clean.first_failure h.valid.positive (by omega) h.pure miss
  have bound : b ≤ (letters A.text).length := by
    have last := start.bounds
    unfold width at last
    by_cases yes : b ≤ (letters A.text).length
    · exact yes
    exact (signal_end (Nat.le_refl _) (c.unmarked (letters A.text).length (by omega) (by omega))).elim
  have tail := c.inside (u:=b-100*s.R) (by omega) (Nat.le_refl _)
  have := A.space.align
  exact ⟨b,lo,hi,⟨bound,⟨⟨by omega,f.q.val,h.valid.positive,by omega,tail.period,fail⟩,
    tail.unmarked⟩⟩,c,fail⟩

theorem full :
    let b := A.ends.br (atCenter u f v)
    endAt u f ≤ b ∧ b ≤ endAt u f+10*g.d ∧
      Clean A.observed (headAt u+1) b f.q.val ∧ A.observed b ≠ A.observed (b-f.q.val) := by
  obtain ⟨b,l,hb,br,c,ne⟩ := h.failure
  let P : Port A.text b := ⟨_,_,_,_,_,h.output,h.active,l,hb⟩
  have eq : A.ends.br (atCenter u f v)=b := by
    change Tape.br T R s A.text P.place = b
    rw [←P.adjust_eq A.syntax_ok A.space.facts.2.2.2.1 T R s,br.br_eq A.space]
  dsimp only
  rw [eq]
  exact ⟨l,hb,c,ne⟩

theorem low : GSH.Sites.Low s A.observed (headAt u+1) (A.ends.br (atCenter u f v)) :=
  ⟨f.q.val,h.valid.positive,by rw [A.space.align]; exact f.q.isLt,h.full.2.2.1.period⟩

end Installed
end
end GSH.Mixed.Geom
