module

public import GSH.Incidence.Between
public import GSH.Mixed.Preimage

@[expose] public section

/-!
Every ordinary regular test on the exact ordered interval
between two letter gaps. Save both the leading product and
the complete transformation of the trailing zero steps.
-/
set_option autoImplicit false
namespace GSH.Mixed.Cold
open Avoider Geom Geom.Tape
open scoped Classical
noncomputable section
universe w
variable {A M V D : Type} {d i j k : Nat} {T : Action A M V}
    {x y z t : Tape A M D d} {a : Symbol A M D d}

namespace Capsule
variable (C : Capsule (Symbol A M D d))

def gapScan : Capsule (Symbol A M D d) where
  State := Prop × C.State × (C.State → C.State)
  small := PacketSpec.props.prod (C.small.prod C.functions)
  nil := (True,C.nil,id)
  add a w :=
    if headAt [a]=0 ∧ w.1 then (True,w.2.1,C.add a ∘ w.2.2)
    else (False,C.add a w.2.1,w.2.2)

theorem split_read (t : Tape A M D d) :
    C.gapScan.read t=(headAt t=0,C.read (lead t),C.act (remnant t)) := by
  induction t with
  | nil =>
    simp only [read_nil,show headAt ([] : Tape A M D d)=0 from rfl,eq_self]
    rfl
  | cons a t ih =>
    rw [read_cons,ih]
    by_cases h : headAt (a::t)=0
    · have he := h
      rw [head_cons] at he
      have u : headAt [a]=0 := by omega
      have v : headAt t=0 := by omega
      rw [lead_zero h,remnant_zero h,lead_zero v,remnant_zero v]
      simp only [gapScan,h,u,v,eq_self,and_self,ite_true]
      rfl
    · have e : ¬(headAt [a]=0 ∧ headAt t=0) := by
        rw [head_cons] at h;omega
      rw [lead_cons_pos (by omega),remnant_cons_pos (by omega)]
      simp only [gapScan,e,ite_false,h,read_cons]

end Capsule

namespace Arc
theorem sectionTest {X : Sort w} {f : Tape A M D d → X}
    (h : Observable f) : Arc (fun t i j => f (Tape.between t i j)) := by
  obtain ⟨C,S⟩ := h
  refine ⟨C.gapScan,?_⟩
  intro x y z a b c i j _
  rw [C.split_read,C.split_read] at i j
  have u := (Prod.mk.inj (Prod.mk.inj i).2).2
  have v := (Prod.mk.inj (Prod.mk.inj j).2).1
  have e := (Prod.mk.inj j).1
  dsimp only
  rw [between_three,between_three]
  apply S
  by_cases q : headAt y=0
  · rw [ite_eq_left q,ite_eq_left (e ▸ q)]
  rw [ite_eq_right q,ite_eq_right (e ▸ q)]
  rw [C.read_append,C.read_append,u,v]

theorem product (T : Action A M V) (hm : Listed M) :
    Arc (fun (t : Tape A M D d) i j => Tape.prod T (Tape.between t i j)) :=
  sectionTest (Observable.prod T hm)

end Arc
end
end GSH.Mixed.Cold
