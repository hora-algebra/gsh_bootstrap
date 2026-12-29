module

public import GSH.Dispatch.Checkpoint
public import GSH.Mixed.Geom.Angular

@[expose] public section

/-!
A single clearance bit for a whole set of possible positions.
Both the ordinary and the pure set use the same physical name
table on the suffix. All quantities here are in the actual
cost and letter units of a validated tape.
-/
set_option autoImplicit false
namespace GSH.Dispatch
open Mixed Mixed.PacketSpec Mixed.Geom GSH.Avoider
open scoped Classical
noncomputable section
variable {I α M V D : Type} {L : Nat} {g : RawScale} {T : Action α M V}
  {R : Raw α g} {s : GSH.Sites.Scale} {C : Code α M}
  {A : Timeline T R s C L D} {p : Param} {P : GSH.Recall.Path A.line}
  {q i j a b c t x k r m n h : Nat} {θ : Bool}
  {U : Beacon.Tables p} {cat : Beacon.Catalog p} {B : Control.Book I}
  {length : Nat} {W : GSH.Recall.Intervals length} {post : Option Nat}

def bit (s : GSH.Sites.Scale) (θ : Bool) := if θ then s.g/2 else 0

theorem allowed (θ : Bool) (s : GSH.Sites.Scale) : bit s θ ≤ s.g := by
  unfold bit
  split <;> omega

structure Places (A : Timeline T R s C L D) (x k : Nat)
    (span : Nat → Prop) (θ : Bool) (a : Nat) : Prop where
  start : x<a
  seen : A.line.Visible s.δ a (A.line.next x)
  offer : ∀ c, span c → A.offer c (bit s θ)=a
  clear : ∀ c, span c → A.line.Clear (GSH.Sites.front s c (bit s θ)) k

namespace Places
variable {span : Nat → Prop} (w : Places A x k span θ a)
include w

theorem window : Window A.line s.δ x a := by
  have live := w.seen.live
  have bound := A.line.ordered s.δ w.seen.after
  have := A.metric.cost_high (p:=x) (by have := A.line.next_adv x;omega)
  exact ⟨Nat.le_of_lt w.start,by omega⟩

theorem ready (member : span c) :
    A.Arrival x c (bit s θ) (A.line.next x) := by
  have e := w.offer _ member
  have := w.seen.live
  refine ⟨by rw [e];exact w.start,by rw [e];exact w.seen,?_⟩
  have := A.metric.cost_high (p:=x) (by have := A.line.next_adv x;omega)
  change A.line.clock s.δ _ ≤ A.line.clock s.δ _ + _
  omega

theorem near (member : span c) (l : b≤c+k) (u : c≤b+k) : A.offer b (bit s θ)=a := by
  have e : A.offer c (bit s θ) = A.offer b (bit s θ) :=
    GSH.Sites.cleared (w.clear _ member) u l
  exact e.symm.trans (w.offer _ member)

omit w in
theorem ordinary (old : A.line.site x) (live : A.line.next x < A.stop)
    (small : 4*(h+k+1)<s.g) :
    ∃ θ a, Places A x k (fun c => x≤c ∧ c≤x+h) θ a := by
  obtain ⟨a,yes,ok⟩ := A.common_bit small x
  obtain ⟨θ,e⟩ : ∃ θ, bit s θ=a := by
    rcases yes with rfl|rfl
    · exact ⟨false,rfl⟩
    · exact ⟨true,rfl⟩
  subst a
  have r := A.ordinary_start (c:=x) old live (allowed θ s) (by omega) (by omega)
  exact ⟨θ,_,r.later,r.visible,fun c h => (ok _ h.1 h.2).2,fun c h => (ok _ h.1 h.2).1⟩

omit w in
theorem wide (old : A.line.site x) (live : A.line.next x < A.stop) (small : k≤s.R)
    (pure : GSH.Sites.Low s A.observed m n)
    (onset : m≤x+300*s.R) (right : x+500*s.R≤n) :
    ∃ θ a, Places A x k (fun c => m≤c+300*s.R ∧ c+500*s.R≤n) θ a := by
  have r := A.ordinary_start (c:=x) old live (allowed false s) (by omega) (by omega)
  exact ⟨false,_,r.later,r.visible,
    fun c ok => A.pure_offer pure (allowed _ s) (allowed _ s) ok.1 ok.2 onset right,
    fun c ok => A.pure_clear pure (allowed _ s) small ok.1 ok.2⟩

end Places

end
end GSH.Dispatch
