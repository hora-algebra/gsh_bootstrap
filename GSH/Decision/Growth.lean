module

public import GSH.Decision.Tables

@[expose] public section

set_option autoImplicit false
namespace GSH.Decision
variable {A Q : Type} {states : List Q} {alphabet : List A}
  {C : Machine A Q} {f g : Q → Q} {m n i j : Nat}

/-- Endomorphism of the state set read from left to right. -/
def move (C : Machine A Q) (w : Word A) (q : Q) := w.foldl C.update q

def extend (C : Machine A Q) (f : Q → Q) (a : A) : Q → Q :=
  fun q => f (C.update q a)

theorem move_cons (C : Machine A Q) (w : Word A) (a : A) :
    move C (a::w)=extend C (move C w) a := rfl

theorem move_append (C : Machine A Q) (u v : Word A) (q : Q) :
    move C (u++v) q=move C v (move C u q) := List.foldl_append

def successors (C : Machine A Q) (alphabet : List A) (fs : List (Q → Q)) :=
  fs.flatMap fun f => alphabet.map (extend C f)

variable {fs : List (Q → Q)}

theorem mem_succ :
    g ∈ successors C alphabet fs ↔ ∃ f ∈ fs, ∃ a ∈ alphabet, extend C f a=g := by
  simp only [successors,List.mem_flatMap,List.mem_map]

variable [DecidableEq Q]

def fresh (states : List Q) (fs : List (Q → Q)) (g : Q → Q) : Bool :=
  !(fs.any fun f => decide (states.map f=states.map g))

theorem fresh_iff (full : ∀ q, q ∈ states) :
    fresh states fs g=true ↔ g ∉ fs := by
  have same (a b : Q → Q) : states.map a=states.map b ↔ a=b :=
    ⟨fun eq => funext fun x => List.map_inj_left.mp eq x (full x),
      fun eq => congrArg (fun x => states.map x) eq⟩
  simp [fresh,←Bool.not_eq_true,List.any_eq_true,same]

/-- Add one missing transformation, restarting the search after an addition. -/
def collect (C : Machine A Q) (alphabet : List A) (states : List Q) :
    Nat → List (Q → Q) → List (Q → Q)
  | 0,fs => fs
  | n+1,fs =>
    match (successors C alphabet fs).find? (fresh states fs) with
    | none => fs
    | some g => collect C alphabet states n (g::fs)

def transitions (C : Machine A Q) (alphabet : List A) (states : List Q) :=
  collect C alphabet states (states.length^states.length) [id]

end GSH.Decision
