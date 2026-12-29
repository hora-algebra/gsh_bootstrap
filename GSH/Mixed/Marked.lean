module

public import GSH.Mixed.MarkedName

@[expose] public section

/-!
A mark at one specific letter coordinate and tests of a
possibly distant configuration determined by that mark.
Coordinates themselves are not read as finite data.
-/
set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Geom.Tape Avoider
open scoped Classical
noncomputable section
universe u v w

variable {α M D : Type} {d : Nat} {X : Sort u} {Y : Sort v} {Z : Sort w}

def Marked (p : Tape α M D d → Nat → X) :=
  Bilateral (fun x y => p (x++y) (headAt x))

theorem Probe.current {p : Tape α M D d → Nat → X} (h : Probe p) : Marked p := h.now

namespace Marked
variable {p : Tape α M D d → Nat → X}
variable {q : Tape α M D d → Nat → Y}

theorem raw (h : Marked p) :
    Bilateral (fun x y => p (x++y) (headAt x)) := h

theorem two (h : Marked p) (v : Marked q) (k : X → Y → Z) :
    Marked (fun t i => k (p t i) (q t i)) := h.raw.two v.raw k

theorem map (h : Marked p) (k : X → Y) :
    Marked (fun t i => k (p t i)) := h.raw.map k

theorem by_equal (h : Marked p)
    (eq : ∀ t i u j, i≤headAt t → j≤headAt u → p t i=p u j → q t i=q u j) :
    Marked q :=
  h.raw.by_equal (fun a b x y => eq _ _ _ _ (by rw [head_advance];omega) (by rw [head_advance];omega))

theorem left (h : Marked p) : Arc (fun t i _ => p t i) := by
  apply (Tri.combineRight h.raw).congr
  intro x y z
  rw [List.append_assoc]

theorem right (h : Marked p) : Arc (fun t _ j => p t j) := Tri.combineLeft h.raw

theorem word {f : Tape α M D d → X} (h : Observable f) : Marked (fun t _ => f t) :=
  Bilateral.joined h

theorem before {f : Tape α M D d → Nat → X}
    (h : Observable (fun x : Tape α M D d => f [] (headAt x)))
    (invariant : ∀ t n, f t n=f [] n) : Marked f := by
  unfold Marked
  simp only [invariant]
  exact Bilateral.left h

variable {B : Type} {p : Tape α M D d → Nat → Nat → Prop}
  {g : Tape α M D d → Nat → Nat → B}
  {r : Tape α M D d → Nat → Option B}

def Graph (p : Tape α M D d → Nat → Nat → Prop)
    (g : Tape α M D d → Nat → Nat → B) (r : Tape α M D d → Nat → Option B) :=
  ∀ t i y, i≤headAt t → (r t i=some y ↔
    ∃ j, i≤j ∧ j≤headAt t ∧ p t i j ∧ g t i j=y)

theorem Graph.read (h : Graph p g r) (x y : Tape α M D d) (b : B) :
    r (x++y) (headAt x)=some b ↔
      ∃ u v, y=u++v ∧ p (x++u++v) (headAt x) (headAt (x++u)) ∧
        g (x++u++v) (headAt x) (headAt (x++u))=b := by
  rw [h _ _ _ (by rw [head_advance];omega)]
  constructor
  · rintro ⟨j,lo,hi,yes,z⟩
    rw [head_advance] at hi
    obtain ⟨u,v,rfl,eq⟩ := split_letters y (j-headAt x) (by omega)
    have move : j=headAt (x++u) := by rw [head_advance];omega

    subst j
    exact ⟨u,v,rfl,by rw [List.append_assoc];exact yes,by rw [List.append_assoc];exact z⟩
  · rintro ⟨u,v,rfl,p,z⟩
    rw [←List.append_assoc]
    exact ⟨_,by rw [head_advance];omega,by rw [head_advance (x++u)];omega,p,z⟩

theorem dynamic (a : Arc p) (b : Arc g) (h : Graph p g r) : Marked r := by
  obtain ⟨C,s⟩ := (a.two b Prod.mk).marks
  refine ⟨C.cuts,?_⟩
  have transfer {x y v w : Tape α M D d} (e : C.cuts.read x=C.cuts.read y)
      (f : C.cuts.read v=C.cuts.read w) (u : B)
      (k : r (x++v) (headAt x)=some u) : r (y++w) (headAt y)=some u := by
    obtain ⟨l,r,d,p,g⟩ := (h.read _ _ _).mp k
    obtain ⟨m,n,o,a,b⟩ := Capsule.relocate f d
    have pair := s (Capsule.unmark e) a b
    exact (h.read _ _ _).mpr ⟨m,n,o,(Iff.of_eq (congrArg Prod.fst pair)).mp p,
      (congrArg Prod.snd pair).symm.trans g⟩
  intro x y v w e f
  dsimp only
  cases k : r (x++v) (headAt x) with
  | some u => exact (transfer e f u k).symm
  | none =>
    cases j : r (y++w) (headAt y) with
    | none => rfl
    | some u => exact k.symm.trans (transfer e.symm f.symm u j)

end Marked
end
end GSH.Mixed.Cold
