module

public import GSH.Mixed.Delays

@[expose] public section

/-!
An arbitrary fixed signed displacement inside a letter track.
For a negative displacement, sufficiently early gaps read the
first symbol by convention. The empty prefix reads the suffix.
-/
set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Avoider
open scoped Classical
noncomputable section
variable {A α M V D : Type} {d : Nat}

theorem Passes.reverse : Passes (fun x : List A => x.reverse) := by
  intro C
  have e (x : List A) (s : C.State) :
      C.act x.reverse s=x.foldl (fun r a => C.add a r) s := by
    induction x generalizing s with
    | nil => rfl
    | cons a x ih => rw [List.reverse_cons,Capsule.act_append]; exact ih _
  unfold Capsule.read
  simp only [e]
  exact Observable.foldl C.small _ _

namespace Observable

theorem element (ha : Listed A) (i : Nat) :
    Observable (fun x : List A => x[i]?) := by
  induction i with
  | zero =>
    let C : Capsule A := ⟨Option A,ha.opt,none,fun a _ => some a⟩
    have e (x) : C.read x=x[0]? := by cases x <;> rfl
    exact ⟨C,fun x y h => (e x).symm.trans (h.trans (e y))⟩
  | succ i ih =>
    obtain ⟨C,h⟩ := ih
    let B : Capsule A := ⟨C.State × Option A,C.small.prod ha.opt,
      (C.nil,none),fun a b => (C.add a b.1,(C.applyTo b.1)[i]?)⟩
    have e (x) : B.read x=(C.read x,x[i+1]?) := by
      induction x with
      | nil => rfl
      | cons a x ih =>
        rw [Capsule.read_cons,ih]
        exact Prod.ext rfl (h (C.on_read x))
    exact ⟨B,fun x y b => by rw [e,e] at b; exact congrArg Prod.snd b⟩

theorem back (ha : Listed A) (i : Nat) :
    Observable (fun x : List A => x[x.length-(i+1)]?) := by
  have h : Observable (fun x : List A => if i+1≤x.length then x.reverse[i]? else x[0]?) := by
    apply (((minimum (i+1)).two ((element ha i).via Passes.reverse)
      (fun p a b => if p then a else b)).two (element ha 0) (fun k v => k v)).by_equal
    intro x y u
    split <;> split <;> simp_all
  have e (x : List A) :
      (if i+1≤x.length then x.reverse[i]? else x[0]?)=x[x.length-(i+1)]? := by
    split
    next b => rw [List.getElem?_reverse b,show x.length-1-i=x.length-(i+1) by omega]
    next b => rw [show x.length-(i+1)=0 by omega]
  simp only [e] at h
  exact h

end Observable

theorem Passes.scan (T : Action α M V) (hm : Listed M) (s : Option M) :
    Passes (fun t : Tape α M D d => (Tape.scan T s t).1) := by
  let tr : Track (Symbol α M D d) (Decorated α M) :=
    ⟨Option M,hm.opt,s,Observable.add T,.still _,
      fun r a _ => (Tape.scan T r [a]).1⟩
  have eq (t : Tape α M D d) (r : Option M) :
      tr.run t r=(Tape.scan T r t).1 := by
    induction t generalizing r with
    | nil => rfl
    | cons a t ih => rw [Track.run,ih]; cases a <;> rfl
  have e : tr.output=(fun t => (Tape.scan T s t).1) := funext fun t => eq t s
  rw [←e]
  exact tr.finite

end
end GSH.Mixed.Cold
