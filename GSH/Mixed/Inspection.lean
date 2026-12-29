module

public import GSH.Mixed.Dependent
public import GSH.Mixed.Vote

@[expose] public section

/-!
A finite description of the comparisons common to all editions
of a booklet. A fresh key i+1 is represented by cut i. The
installed key zero can also be examined from any cut i.
-/
set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Geom.Tape Avoider GSH.Recall Hot Hot.Booklet GSH.Control
open PacketSpec (Param)
open Hot.Agenda (key)
open scoped Classical
noncomputable section
variable {A K Y V M D : Type} {p : Param} {d : Nat} {F : FrameTimes} {U : Beacon.Tables p}
  {B : List A → Booklet p K Y V} {w : Bool} {i j : Nat}


def readMsg (v : Opening p) : Message p :=
  ⟨v.present,v.isSlot,v.row,v.life,v.column,v.weak⟩

structure Inspection (B : List A → Booklet p K Y V) : Prop where
  length : ∀ t, (B t).size=t.length
  zero : ∀ t, (B t).clock 0=(B t).clock 1
  old : Observable (fun t => readMsg ((B t).notice 0))
  active : Pos (fun t i => readMsg ((B t).notice (i+1)))
  finish : Span (fun t i j => ((B t).notice (i+1)).last=j+1)
  gap : ∀ m, Span (fun t i j => (B t).clock (i+1)+m≤(B t).clock (j+1))

structure Designated (B : List A → Booklet p K Y V) : Prop where
  within : ∀ t i, ((B t).request i).pos≤t.length
  graph : ∀ w, Span (fun t i j => ((B t).request (key w i)).pos=j)
  flags : ∀ w, Pos (fun t i => let r := (B t).request (key w i); (r.general,r.terminal))

namespace Inspection
variable (h : Inspection B)
include h

theorem message (w : Bool) : Pos (fun t i => readMsg ((B t).notice (key w i))) := by
  cases w
  · exact h.active
  exact Pos.word h.old

theorem role (w : Bool) : Pos (fun t i => (B t).kind (key w i)) := by
  apply (h.message w).by_equal
  intro t i v j _ _ eq
  have slot := congrArg Message.isSlot eq
  change ((B t).notice (key w i)).isSlot=((B v).notice (key w j)).isSlot at slot
  unfold kind
  rw [slot]
  cases w <;> simp [key]

theorem advance (m : Nat) :
    Span (fun t i j => (B t).clock (j+1)≤(B t).clock (i+1)+m) :=
  ((h.gap (m+1)).map Not).iff (fun _ _ _ _ _ => by omega)

theorem align :
    Span (fun t i j => (B t).clock (i+1)=(B t).clock (j+1)) :=
  (h.advance 0).iff (fun t _ _ l _ => by
    have := (B t).ordered (Nat.add_le_add_right l 1)
    omega)

theorem upTo (m : Nat) (w : Bool) :
    Span (fun t i j => (B t).clock (j+1)≤(B t).clock (key w i)+m) := by
  cases w
  · exact h.advance m
  apply (h.advance m).initial.right.iff
  intro t _ _ _ _
  simp only [key,ite_true,Nat.zero_add,h.zero]

theorem passed (w : Bool) :
    Span (fun t i j => ((B t).notice (key w i)).last<j+1) := by
  cases w
  · apply (h.finish.between Span.positive).iff
    intro t i j _ _
    change _ ↔ ((B t).notice (i+1)).last<j+1
    have := (B t).forward (i+1)
    constructor
    · rintro ⟨k,_,_,e,l⟩;omega
    intro l
    exact ⟨((B t).notice (i+1)).last-1,by omega,by omega,by omega,by omega⟩
  apply (Pos.fixed True).left.iff
  intro t i j _ _
  change True ↔ ((B t).notice 0).last<j+1
  rw [(B t).plain _ (B t).installed]
  simp

theorem expires_late (w : Bool) (m : Nat) :
    Span (fun t i j => (B t).clock ((B t).notice (key w i)).last+m<(B t).clock (j+1)) := by
  cases w
  · apply (h.finish.between (h.gap (m+1))).iff
    intro t i j _ _
    change _ ↔ (B t).clock ((B t).notice (i+1)).last+m<(B t).clock (j+1)
    constructor
    · rintro ⟨k,_,_,e,l⟩;rw [e];omega
    intro l
    have := (B t).forward (i+1)
    have b : ((B t).notice (i+1)).last<j+1 :=
      Nat.lt_of_not_ge fun bad => by have := (B t).ordered bad;omega
    have k : ((B t).notice (i+1)).last-1+1=((B t).notice (i+1)).last := by omega
    exact ⟨_,by omega,by omega,k.symm,by rw [k];omega⟩
  apply ((h.upTo m true).map Not).iff
  intro t i j _ _
  change _ ↔ (B t).clock ((B t).notice 0).last+m<(B t).clock (j+1)
  rw [(B t).plain _ (B t).installed]
  exact Nat.not_le

theorem expires_span (w : Bool) :
    Span (fun t i j => (B t).expires (key w i) (j+1)) :=
  ((h.message w).left.map Message.life).bind
    (g:=fun m t i j => (B t).clock ((B t).notice (key w i)).last+m<(B t).clock (j+1))
    (h.expires_late w)

end Inspection
end
end GSH.Mixed.Cold
