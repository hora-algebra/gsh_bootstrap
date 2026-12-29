module

public import GSH.Mixed.Geom.Seals
public import GSH.Mixed.Cycle
public import GSH.Mixed.Geom.Decorated

@[expose] public section

/-!
Regular tests on the projected tape and on the decorated
subsequence of its letters. In particular arbitrary stretches
of zero symbols are scanned in order, even in empty frames.
-/
set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Avoider
noncomputable section
variable {α M V D E : Type} {d : Nat}

namespace Observable

theorem foldr {A B : Type} (h : Listed B) (b : B) (f : A → B → B) :
    Observable (fun x : List A => x.foldr f b) :=
  of_read ⟨B,h,b,f⟩

theorem foldl {A B : Type} (h : Listed B) (b : B) (f : B → A → B) :
    Observable (fun x : List A => x.foldl f b) := by
  let C : Capsule A := ⟨B → B,arrows h h,id,fun a g s => g (f s a)⟩
  have t (x : List A) (s : B) : C.read x s=x.foldl f s := by
    induction x generalizing s with
    | nil => rfl
    | cons a x ih => exact ih (f s a)
  exact ⟨C,fun x y e => (t x b).symm.trans ((congrFun e b).trans (t y b))⟩

theorem prod (T : Action α M V) (hm : Listed M) :
    Observable (fun t : Tape α M D d => Tape.prod T t) := by
  suffices (fun t : Tape α M D d => Tape.prod T t)=
      fun t => t.foldr (fun a s => T.mul (a.value T) s) T.unit by
    rw [this]
    exact foldr hm _ _
  funext t
  induction t with
  | nil => rfl
  | cons a t ih => exact congrArg (T.mul (a.value T)) ih

def add (T : Action α M V) (s : Option M) (a : Symbol α M D d) : Option M :=
  (Tape.scan T s [a]).2

theorem carry (T : Action α M V) (s : Option M) (x : Tape α M D d) :
    (Tape.scan T s x).2=x.foldl (add T) s := by
  induction x generalizing s with
  | nil => rfl
  | cons a x ih => cases a <;> exact ih _

theorem lastGap (T : Action α M V) (hm : Listed M) :
    Observable (fun t : Tape α M D d => Tape.lastGap T t) := by
  simp only [Tape.lastGap,carry]
  exact foldl hm.opt _ _

end Observable

namespace Passes

theorem keep {A B : Type} (g : A → Option B) :
    Passes (fun x => x.filterMap g) := by
  have e : (fun x : List A => x.flatMap fun a => (g a).toList)=(fun x => x.filterMap g) := by
    funext x
    induction x with
    | nil => rfl
    | cons a x ih => rw [List.flatMap_cons,ih,List.filterMap_cons]; cases g a <;> rfl
  rw [←e]
  exact single _

theorem letters : Passes (fun t : Tape α M D d => Tape.letters t) :=
  keep _

theorem assigned : Passes (fun t : Tape α M D d => Tape.assignment t) :=
  keep _

theorem payload (g : D → E) : Passes (fun t : Tape α M D d => Tape.mapPayload g t) :=
  letter _

theorem decorated (T : Action α M V) (hm : Listed M) :
    Passes (fun t : Tape α M D d => Tape.decorated T t) := by
  let tr : Track (Symbol α M D d) (Decorated α M) :=
    ⟨Option M,hm.opt,none,Observable.add T,.still _,
      fun s a _ => (Tape.scan T s [a]).1⟩
  have eq (t : Tape α M D d) (s : Option M) :
      tr.run t s=(Tape.scan T s t).1 := by
    induction t generalizing s with
    | nil => rfl
    | cons a t ih => rw [Track.run,ih]; cases a <;> rfl
  have e : tr.output=(fun t => Tape.decorated T t) := funext fun t => eq t none
  rw [←e]
  exact tr.finite

end Passes
end
end GSH.Mixed.Cold
