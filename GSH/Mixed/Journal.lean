module

public import GSH.Mixed.Trail
public import GSH.Mixed.PortSlot
public import GSH.Incidence.Index

@[expose] public section

/-!
The chronological history records the final letter of each
paid prefix. All geometric and angular probes use the same
tape with these indications removed. No new indication can
be attached solely to a zero-width operation.
-/
set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Geom.Tape Avoider GSH.Recall
open scoped Classical
noncomputable section
variable {α β M D V : Type} {d L : Nat} {g : RawScale} {s : GSH.Sites.Scale}


def relabel (f : α → β) : Symbol α M D d → Symbol β M D d
  | .letter a => .letter (f a)
  | .input q v k => .input q (f ∘ v) k
  | .stamp m => .stamp m
  | .mark => .mark
  | .output k l a => .output k l a

theorem relabel_letters (f : α → β) (x : Tape α M D d) :
    letters (x.map (relabel f))=(letters x).map f := by
  induction x with
  | nil => rfl
  | cons s x ih =>
    unfold letters at *
    cases s <;> simp [relabel,List.filterMap_cons,Symbol.literal,ih]

@[simp] theorem relabel_head (f : α → β) (x : Tape α M D d) :
    headAt (x.map (relabel f))=headAt x := by simp [headAt,relabel_letters]

@[simp] theorem relabel_index (f : α → β) (x : Tape α M D d) (i : Nat) :
    index (x.map (relabel f)) i=index x i := by
  induction x generalizing i with
  | nil => rfl
  | cons a x ih =>
    cases i with
    | zero => simp
    | succ i =>
      rw [List.map_cons,index_cons (Nat.zero_lt_succ _),index_cons (Nat.zero_lt_succ _),ih]
      simp only [show headAt [relabel (M:=M) (D:=D) (d:=d) f a]=headAt [a] from
        relabel_head f [a]]

abbrev Journal (α M D : Type) (d : Nat) := Tape (α × Bool) M D d

namespace Journal
variable {w t r : Journal α M D d} {x y z : Tape α M D d} {i j k m n : Nat}

def erase (w : Journal α M D d) : Tape α M D d := w.map (relabel Prod.fst)

def plain (x : Tape α M D d) : Journal α M D d := x.map (relabel fun a => (a,false))

@[simp] theorem erase_add (t w : Journal α M D d) :
    erase (t++w)=erase t++erase w := List.map_append
@[simp] theorem plain_add (x y : Tape α M D d) :
    plain (x++y)=plain x++plain y := List.map_append
@[simp] theorem returns (x : Tape α M D d) : erase (plain x)=x := by
  unfold erase Journal.plain
  induction x with
  | nil => rfl
  | cons a x ih => cases a <;> simp [relabel,Function.comp_def,ih]
@[simp] theorem erase_length (w : Journal α M D d) : (erase w).length=w.length := List.length_map _
@[simp] theorem plain_length (x : Tape α M D d) : (plain x).length=x.length := List.length_map _
@[simp] theorem erase_head (w : Journal α M D d) : headAt (erase w)=headAt w := relabel_head _ _
@[simp] theorem plain_head (x : Tape α M D d) : headAt (plain x)=headAt x := relabel_head _ _
@[simp] theorem erase_index (w : Journal α M D d) (i : Nat) :
    index (erase w) i=index w i := relabel_index _ _ _

def finish : Tape α M D d → Journal α M D d
  | [] => []
  | a::t =>
    match t with
    | [] => [relabel (fun x => (x,true)) a]
    | b::w => relabel (fun x => (x,false)) a :: finish (b::w)

@[simp] theorem finish_add (x : Tape α M D d) (a : Symbol α M D d) :
    finish (x++[a])=plain x ++[relabel (fun b => (b,true)) a] := by
  induction x with
  | nil => rfl
  | cons b x ih =>
    cases x with
    | nil => rfl
    | cons c x => simp [finish,plain] at *;exact ih

theorem finish_end {x : Tape α M D d} (h : x≠[]) :
    ∃ y a, x=y++[a] := by
  induction x with
  | nil => contradiction
  | cons b x ih =>
    by_cases k : x=[]
    · subst x;exact ⟨[],b,rfl⟩
    obtain ⟨y,a,rfl⟩ := ih k
    exact ⟨b::y,a,rfl⟩

@[simp] theorem erase_finish (x : Tape α M D d) :
    erase (finish x)=x := by
  by_cases k : x=[]
  · subst x;rfl
  obtain ⟨y,a,rfl⟩ := finish_end k
  rw [finish_add,erase_add,returns]
  cases a <;> rfl

@[simp] theorem finish_head (x : Tape α M D d) :
    headAt (finish x)=headAt x := by rw [←erase_head,erase_finish]

@[simp] theorem finish_length (x : Tape α M D d) :
    (finish x).length=x.length := by rw [←erase_length,erase_finish]

end Journal

theorem Passes.mapped (f : α → β) : Passes (List.map f) := by
  have e : List.map f=fun x => List.flatMap (fun a => [f a]) x := by
    funext x; induction x <;> simp_all
  rw [e];exact Passes.single _

namespace Journal

theorem forgotten : Passes (erase (α:=α) (M:=M) (D:=D) (d:=d)) := Passes.mapped _
theorem clear : Passes (plain (α:=α) (M:=M) (D:=D) (d:=d)) := Passes.mapped _

theorem tagged : Passes (finish (α:=α) (M:=M) (D:=D) (d:=d)) := by
  intro C
  let R : Capsule (Symbol α M D d) := {
    State := Bool × C.State
    small := PacketSpec.bools.prod C.small
    nil := (true,C.nil)
    add a u := (false,C.add (relabel (fun b => (b,u.1)) a) u.2) }
  have e (x : Tape α M D d) :
      R.read x=(x.isEmpty,C.read (finish x)) := by
    induction x with
    | nil => rfl
    | cons a t ih =>
      rw [Capsule.read_cons,ih]
      cases t <;> rfl
  exact ⟨R,fun x y h => (Prod.mk.inj ((e x).symm.trans (h.trans (e y)))).2⟩

end Journal
end
end GSH.Mixed.Cold
