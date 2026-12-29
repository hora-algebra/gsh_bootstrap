module

public import GSH.Incidence.Literal
public import GSH.Mixed.Marked

@[expose] public section

/-! Read a fixed prefix followed by any finite-state test. -/
set_option autoImplicit false
namespace GSH.Mixed.Cold
open Avoider Geom Geom.Tape
open scoped Classical
noncomputable section
universe w
variable {A M V D : Type} {d i j k : Nat} {T : Action A M V}
    {x y z t : Tape A M D d} {a : Symbol A M D d}
namespace Observable

theorem skipOne {X : Sort w} {f : List A → X} (h : Observable f) :
    Observable (fun x => f x.tail) := by
  obtain ⟨C,ok⟩ := h
  let B : Capsule A :=
    ⟨C.State × C.State,C.small.prod C.small,(C.nil,C.nil),fun a t => (C.add a t.1,t.1)⟩
  have e (x : List A) : B.read x=(C.read x,C.read x.tail) := by
    induction x with
    | nil => rfl
    | cons a x ih => rw [Capsule.read_cons,ih];rfl
  refine ⟨B,?_⟩
  intro x y q
  rw [e,e] at q
  exact ok (congrArg Prod.snd q)

theorem skip {X : Sort w} {f : List A → X} (h : Observable f) (n : Nat) :
    Observable (fun x => f (x.drop n)) := by
  induction n with
  | zero => simpa
  | succ n ih =>
    apply ih.skipOne.by_equal
    intro x y e
    cases x <;> cases y <;> simp only [List.tail_nil,List.drop_nil,List.tail_cons,List.drop_succ_cons] at * <;> exact e

theorem initial (ha : Listed A) (n : Nat) : Observable (fun x : List A => x.take n) := by
  have view : Observable (fun x : List A => fun i : Fin n => x[i.val]?) :=
    Observable.families (Listed.fin _) (fun i => Observable.element ha i.val)
  apply ((Observable.cap n).two view Prod.mk).by_equal
  intro x y h
  have m : min n x.length=min n y.length := congrArg Prod.fst h
  apply List.ext_getElem
  · simpa only [List.length_take]
  intro i hi he
  rw [List.getElem_take,List.getElem_take]
  rw [List.length_take] at hi he
  have a : x[i]?=y[i]? := congrFun (congrArg Prod.snd h) ⟨i,by omega⟩
  simpa only [List.getElem?_eq_getElem (show i<x.length by omega),
    List.getElem?_eq_getElem (show i<y.length by omega),Option.some.injEq] using a

theorem mult (T : Action A M V) (hm : Listed M) : Observable T.prod := by
  have q : Passes (fun w : Word A => (Tape.plain w : Tape A M Unit 0)) :=
    Passes.letter _
  have e := (Observable.prod T hm).via q
  simpa only [Tape.prod_plain] using e

end Observable
end
end GSH.Mixed.Cold
