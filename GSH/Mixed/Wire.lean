module

public import GSH.Mixed.Admission

@[expose] public section

/-!
External controls are read only at a seal, after the numerical
step of the seal itself. This works also for immediately adjacent
frames and an arbitrary number of seals at the same letter gap.
-/
set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Avoider
noncomputable section

variable {α M V I D P : Type} {d : Nat}

abbrev Wire (α M D P : Type) (d : Nat) := Tape α M (D × P) d

namespace Wire

def bare (w : Wire α M D P d) := Tape.mapPayload Prod.fst w
def external (w : Wire α M D P d) := (Tape.assignment w).map Prod.snd

@[simp] theorem bare_append (x y : Wire α M D P d) : bare (x++y)=bare x++bare y :=
  Tape.mapPayload_append _ _ _

@[simp] theorem bare_prod (T : Action α M V) (w : Wire α M D P d) :
    Tape.prod T (bare w)=Tape.prod T w :=
  Tape.mapPayload_prod T _ _

@[simp] theorem bare_letters (w : Wire α M D P d) :
    Tape.letters (bare w)=Tape.letters w := Tape.mapPayload_letters _ _

@[simp] theorem bare_seals (w : Wire α M D P d) :
    Tape.seals (bare w)=Tape.seals w := Tape.mapPayload_seals _ _

@[simp] theorem bare_length (w : Wire α M D P d) : (bare w).length=w.length :=
  List.length_map _

@[simp] theorem external_append (x y : Wire α M D P d) :
    external (x++y)=external x++external y := by simp [external]

@[simp] theorem external_count (w : Wire α M D P d) :
    (external w).length=Tape.seals w := by simp [external]

theorem cut (w : Wire α M D P d) :
    Tape.cutSeal (bare w)=(bare (Tape.cutSeal w).1,bare (Tape.cutSeal w).2) := by
  rcases Tape.through_or_clear w with last|none
  · have h : Tape.Through (bare (Tape.cutSeal w).1) := by
      obtain ⟨p,i,k,u,e,z,s⟩ := last
      refine ⟨bare p,i,k,u.1,by rw [e,bare_append]; rfl,by simpa,s⟩
    have e := h.split (bare (Tape.cutSeal w).2)
    rw [←bare_append,Tape.combined] at e
    exact e
  · rw [Tape.noSeal none,Tape.noSeal (by simpa using none : Tape.seals (bare w)=0)]
    rfl

end Wire

variable {q : Inquiry (Symbol α M D d) I V}
variable (c : q.Reader)

/-- The external assignment can have arbitrary syntax because it
never enters the alphabet inspected by the ordinary controller. -/
structure Interface (P : Type) where
  reset : Fin (3*d+1) → Kind → D → P → c.C.Prefix

namespace Interface

variable {c} (H : Interface c P) (T : Action α M V)

def replace (a : Symbol α M (D × P) d) (s : c.C.Prefix) : c.C.Prefix :=
  match a with
  | .output i k u => if k.hard then H.reset i k u.1 u.2 else s
  | _ => s

def tick (z : c.Display) (a : Symbol α M (D × P) d) : c.Display :=
  let y := c.move T z (a.mapPayload Prod.fst)
  (H.replace a y.1,y.2)

def walk (z : c.Display) (w : Wire α M D P d) := w.foldl (H.tick T) z

@[simp] theorem walk_nil (z : c.Display) : H.walk T z []=z := rfl
@[simp] theorem walk_cons (z : c.Display) (a : Symbol α M (D × P) d)
    (t : Wire α M D P d) : H.walk T z (a::t)=H.walk T (H.tick T z a) t := rfl

theorem walk_append (z : c.Display) (u v : Wire α M D P d) :
    H.walk T z (u++v)=H.walk T (H.walk T z u) v := List.foldl_append

theorem undone (z : c.Display) {a : Symbol α M (D × P) d} (h : a.isSeal=false) :
    H.tick T z a=c.move T z (a.mapPayload Prod.fst) := by
  cases a <;> simp only [Symbol.isSeal] at h <;> simp [tick,replace, *]

end Interface
end
end GSH.Mixed.Cold
