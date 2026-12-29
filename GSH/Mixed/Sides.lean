module

public import GSH.Mixed.Refusals
public import GSH.Mixed.Tally

@[expose] public section

set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Geom.Tape Avoider GSH.Recall Hot Hot.Booklet GSH.Control
open PacketSpec (Param)
open Hot.Agenda (key)
open scoped Classical
noncomputable section
variable {A K Y V M D : Type} {p : Param} {d : Nat} {F : FrameTimes} {U : Beacon.Tables p}
  {B : List A → Booklet p K Y V} {w : Bool} {i j : Nat}

variable {α J : Type} {T : Action α M V}
variable (G : Agenda T p D K Y J d)


theorem Quad.congr {X : Type} {f g : List X → List X → List X → List X → Prop}
    (h : Quad f) (e : ∀ a b c d, f a b c d ↔ g a b c d) : Quad g := by
  rw [←show f=g from funext (fun a => funext (fun b =>
    funext (fun c => funext (fun d => propext (e a b c d)))))]
  exact h

theorem never_old (B : Booklet p K Y V) :
    ¬B.Reject F U 0 0 := by
  rintro ⟨_,m|k|n⟩
  · exact Nat.not_lt_zero _ m.1
  · exact B.installed (B.slot.mp k.1.2.1)
  exact Nat.not_lt_zero _ n.1

theorem subsequent (q : Hot.Entry p.L K Y) (w : Bool)
    (h : Inspection (G.poll q.1)) (f : Designated (G.poll q.1)) :
    Quad (G.checkRight q w) := by
  apply (h.reject_after G.times G.table w f).raw.tail.congr
  intro x a b y
  rw [←List.append_assoc (x++a)]
  unfold Agenda.checkRight Agenda.refuse
  rw [←List.append_assoc x]

theorem previous (q : Hot.Entry p.L K Y) (w : Bool)
    (h : Inspection (G.poll q.1)) (f : Designated (G.poll q.1)) :
    Quad (G.checkLeft q w) := by
  cases w
  · have a := h.reject_before G.times G.table true
    have b := h.reject_before G.times G.table false
    apply (a.raw.tail.two b.raw.tail Or).congr
    intro x y z w
    rw [←List.append_assoc (x++y)]
    exact Iff.rfl
  apply (h.reject_after G.times G.table true f).same.left.raw.tail.congr
  intro x y z w
  rw [←List.append_assoc (x++y)]
  change _ ↔ (G.poll _ _).Reject _ _ 0 0 ∨ _
  exact ⟨Or.inr,fun e => e.resolve_left (never_old _)⟩

end
end GSH.Mixed.Cold
