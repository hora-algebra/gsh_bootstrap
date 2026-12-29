module

public import GSH.Compare.Notes
public import GSH.Counter.Status

@[expose] public section

/-!
All provisional decisions, including the preference of a passing
signature to the fallback. If the report is false, it need not
be meaningful unless the two complete tags agree.
-/
set_option autoImplicit false
namespace GSH.Compare
noncomputable section
open Classical
variable {D E G T : Type} {d f : D} {e h : E} {g k : G} {i j : T}

open Counter

def ldata : Letter D E G → Option D
| .inl (d,_) => some d
| .inr _ => none

def rdata : Letter D E G → Option E
| .inl (_,e) => some e
| .inr _ => none

def fallback : Report D E G → Status D E
| none => .blank
| some (u,v) => ⟨ldata u,rdata v⟩

def resolve (w : Vector D E G) (b : Flags) (r : Report D E G) : Status D E :=
  if l : ∃ d, A d w ∧ b.west ∧ b.someL then ⟨some l.choose,none⟩
  else if q : ∃ e, R e w ∧ b.east ∧ b.someR then ⟨none,some q.choose⟩
  else if (F w ∧ b.noneL) ∨ ((∃ g, Z g w) ∧ b.noneR) then .blank else fallback r

def Book.read (a : Book D E G T) (r : Report D E G) (z : Word D E G T) :=
  resolve (first z) (a.flag r z) r

namespace Book.near
variable {a : Book D E G T} {x y z : Word D E G T} {r : Report D E G}
    (n : a.near x y z)
include n

theorem from_left (l : a.L i x) (m : a.tag i=.inl (d,e)) (u : a.passes y 100) (r : Report D E G) :
    a.read r z=⟨some d,none⟩ := by
  have w := n.left l m u r
  unfold read resolve
  split
  · rename_i b
    rw [b.choose_spec.1.unique w.1]
  · rename_i b
    exact (b ⟨d,w⟩).elim

theorem from_right (l : ∀ s, x s=0) (w : a.Q j y) (m : a.tag j=.inl (d,e)) (r : Report D E G) :
    a.read r z=⟨none,some e⟩ := by
  have u := n.right l w m r
  unfold read resolve
  split
  · rename_i b
    exact (b.choose_spec.1.notR u.1).elim
  split
  · rename_i b
    rw [b.choose_spec.1.unique u.1]
  · rename_i b
    exact (b ⟨e,u⟩).elim

theorem empty (l : ∀ s, permitted s (x s)) (u : a.passes y 100) (r : Report D E G) :
    a.read r z=.blank := by
  have h := n.quiet l u r
  unfold read resolve
  split
  · rename_i b
    exact (b.choose_spec.1.notF h.1).elim
  split
  · rename_i b
    exact (b.choose_spec.1.notF h.1).elim
  rw [ite_eq_left (Or.inl h)]

theorem empty_right (l : ∀ s, x s=0) (w : a.Q j y) (m : a.tag j=.inr g) (r : Report D E G) :
    a.read r z=.blank := by
  have h := n.alone l w m r
  unfold read resolve
  split
  · rename_i b
    exact (b.choose_spec.1.notZ h.1).elim
  split
  · rename_i b
    exact (b.choose_spec.1.notZ h.1).elim
  rw [ite_eq_left (Or.inr ⟨⟨g,h.1⟩,h.2⟩)]


theorem low_high (l : a.L i x) (m : a.tag i=.inl (d,e))
    (w : a.Q j y) (v : a.tag j=.inr g)
    (r : Report D E G) (tag : fallback r=⟨some d,none⟩) :
    a.read r z=⟨some d,none⟩ := by
  have h := l.initial
  have q := w.initial
  rw [m] at h
  rw [v] at q
  have c := n.initial.lowHigh h q
  unfold read resolve
  split
  · rename_i b
    rw [b.choose_spec.1.trueC c]
  split
  · rename_i b
    exact (b.choose_spec.1.notC c).elim
  split
  · rename_i b
    rcases b with ⟨u,_⟩|⟨⟨k,u⟩,_⟩
    · exact (u.notC c).elim
    · exact (u.notC c).elim
  exact tag

theorem high_low (l : a.L i x) (m : a.tag i=.inr g)
    (w : a.Q j y) (v : a.tag j=.inl (d,e))
    (r : Report D E G) (tag : fallback r=⟨none,some e⟩) :
    a.read r z=⟨none,some e⟩ := by
  have h := l.initial
  have q := w.initial
  rw [m] at h
  rw [v] at q
  have c := n.initial.highLow h q
  unfold read resolve
  split
  · rename_i b
    exact (b.choose_spec.1.notCross c).elim
  split
  · rename_i b
    rw [b.choose_spec.1.trueCross c]
  split
  · rename_i b
    rcases b with ⟨u,_⟩|⟨⟨k,u⟩,_⟩
    · exact (u.notCross c).elim
    · exact (u.notCross c).elim
  exact tag

theorem full (l : a.L i x) (w : a.Q j y) (s : i≠j)
    (al : a.freeL i x) (aw : a.freeR j y)
    (tag : r=some (a.tag i,a.tag j)) :
    a.read r z=⟨ldata (a.tag i),rdata (a.tag j)⟩ := by
  cases m : a.tag i with
  | inl u =>
    obtain ⟨d,e⟩ := u
    cases v : a.tag j with
    | inl p =>
      obtain ⟨f,h⟩ := p
      obtain ⟨a₁,a₂,a₃,a₄⟩ := n.unequal_low l m w v s al aw r
      have k := tag
      rw [m,v] at k
      unfold read resolve
      split
      · rename_i b
        exact (a₁ b.choose_spec.2.2).elim
      split
      · rename_i b
        exact (a₃ b.choose_spec.2.2).elim
      split
      · rename_i b
        exact (b.elim (fun p => a₂ p.2) fun p => a₄ p.2).elim
      · rw [k];rfl
    | inr g => exact n.low_high l m w v r (by rw [tag,m,v];rfl)
  | inr g =>
    cases v : a.tag j with
    | inl p =>
      obtain ⟨f,h⟩ := p
      exact n.high_low l m w v r (by rw [tag,m,v];rfl)
    | inr k =>
      obtain ⟨a₁,a₂⟩ := n.unequal_high l m w v s (r:=r) (by rw [tag,m,v];rfl)
      unfold read resolve
      split
      · rename_i b
        exact (a₁ b.choose_spec.2.1).elim
      split
      · rename_i b
        exact (a₂ b.choose_spec.2.1).elim
      split
      · rfl
      · rw [tag,m,v];rfl
end Book.near
end
end GSH.Compare

