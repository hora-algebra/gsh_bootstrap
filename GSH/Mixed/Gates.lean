module

public import GSH.Mixed.Sides

@[expose] public section

/-!
Finite mark tests for an individual offer. The entire order,
including an application to an external cache, is considered as
a value. Only its value at a marked candidate target is read.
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

variable {α J : Type} {T : Action α M V}
variable (G : Agenda T p D K Y J d)


theorem through_test : Observable (Through (α:=α) (M:=M) (D:=D) (d:=d)) := by
  apply (one_regular.two zero_seal (fun a b => a ∧ ¬b)).iff
  intro t
  constructor
  · rintro ⟨a,n⟩
    have e := (through_or_clear t).resolve_right n
    rw [alone.mp a] at e
    exact e
  intro h
  refine ⟨alone.mpr ?_,by rw [h.count];decide⟩
  simpa only [List.append_nil] using h.split []

theorem Pos.tail_empty : Pos (fun t : List A => fun j => j=t.length) := by
  apply (Bilateral.right Observable.empty_word).by_equal
  intro a b c d e
  simpa only [List.length_append,Nat.left_eq_add,List.length_eq_zero_iff] using e

theorem Pos.first_zero : Pos (fun _ : List A => fun j => 0<j) := by
  apply (Bilateral.left (Observable.minimum 1)).by_equal
  intro a b c d e
  exact e

theorem Pos.trim_clear :
    Pos (fun t : Tape α M D d => fun j => seals (t.take j)=0) := by
  apply (Bilateral.left zero_seal).by_equal
  intro a b c d e
  simpa using e

def Cleared (t : Tape α M D d) (j : Nat) (o : Pay.Offer K Y) :=
  0<j ∧ j≤t.length ∧
    if o.command.mode=Pay.Mode.terminalV then j=t.length ∧ Through t
    else seals (t.take j)=0

theorem cleared (o : Pay.Offer K Y) :
    Pos (fun t : Tape α M D d => fun j => Cleared t j o) := by
  have a := (Pos.tail_empty (A:=Symbol α M D d)).two (Pos.word through_test) And
  apply (Pos.first_zero.two (a.two Pos.trim_clear (fun x y =>
    if o.command.mode=Pay.Mode.terminalV then x else y)) And).iff
  intro t i h
  exact ⟨fun ⟨l,e⟩ => ⟨l,h,e⟩,fun ⟨l,_,e⟩ => ⟨l,e⟩⟩

structure Decision (K Y V : Type) where
  valid : Prop
  general : Bool
  terminal : Bool
  order : Pay.Offer K Y
  delta : V

def readReq (v : Request K Y V) : Decision K Y V :=
  ⟨v.valid,v.general,v.terminal,v.order,v.correction⟩

def submitted (B : Booklet p K Y V) (i j : Nat) :=
  if (B.request i).pos=j then some (readReq (B.request i)) else none

def access (B : List A → Booklet p K Y V) (w : Bool) :=
  Span (fun t i j => submitted (B t) (key w i) j)

structure Offers (B : List A → Booklet p K Y V) : Prop extends
    Inspection B, Designated B where
  order : ∀ w, access B w
  charge : Observable (fun t => (B t).defaultCharge)

namespace Inspection
variable (h : Inspection B) (F : FrameTimes) (w : Bool)
include h

def Verify (B : Booklet p K Y V) (F : FrameTimes) (i j : Nat) :=
  (B.notice i).last<j+1 ∧
    (B.kind i=.visit → B.clock i+F.mature ≤ B.clock (j+1))

theorem verify :
    Span (fun t i j => Verify (B t) F (key w i) j) := by
  have k : Span (fun t i j => (B t).kind (key w i)=.visit →
      (B t).clock (key w i)+F.mature ≤ (B t).clock (j+1)) := by
    cases w
    · exact (h.role false).left.two (h.gap F.mature) (fun a b => a=.visit → b)
    apply (Pos.fixed True).left.iff
    intro t i j _ _
    simp [key]
  exact (h.passed w).two k And

theorem room :
    Span (fun t i _ => (B t).clock ((B t).size+1)≤(B t).clock (key w i)+F.terminal) := by
  apply (h.upTo F.terminal w).finalAt.left.iff
  intro t i j _ _
  rw [h.length]

end Inspection
end
end GSH.Mixed.Cold
