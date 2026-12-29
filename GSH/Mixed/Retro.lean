module

public import GSH.Mixed.Around

@[expose] public section

/-!
Reading a value associated with a uniquely marked earlier
position. No bound on the distance and no bound on the
codomain are needed. The left tape is split in the certificate.
-/
set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Geom.Tape Avoider
open scoped Classical
noncomputable section
universe u
variable {α M D B : Type} {d : Nat} {X : Sort u}

namespace Marked
variable {p : Tape α M D d → Nat → Nat → Prop}
  {g : Tape α M D d → Nat → Nat → B}
  {r : Tape α M D d → Nat → Option B}

theorem families {I : Type} (hi : Listed I) {a : Tape α M D d → Nat → I → X}
    (h : ∀ i, Marked (fun t j => a t j i)) : Marked a :=
  Bilateral.families hi (fun i => (h i).raw)

theorem iff {p q : Tape α M D d → Nat → Prop}
    (h : Marked p) (e : ∀ t i, i≤headAt t → (p t i ↔ q t i)) : Marked q :=
  h.raw.iff (fun x y => e _ _ (by rw [head_advance];omega))

theorem partialMap (hB : Listed B)
    (h : ∀ b, Marked (fun t j => r t j=some b)) : Marked r := by
  apply (families (a:=fun t j b => r t j=some b) hB h).by_equal
  intro t i u j _ _ w
  cases k : r t i with
  | some b => exact ((Iff.of_eq (congrFun w b)).mp k).symm
  | none =>
    cases l : r u j with
    | none => rfl
    | some b => exact k.symm.trans ((Iff.of_eq (congrFun w b)).mpr l)

def Reverse (p : Tape α M D d → Nat → Nat → Prop)
    (g : Tape α M D d → Nat → Nat → B) (r : Tape α M D d → Nat → Option B) :=
  ∀ t j y, j≤headAt t → (r t j=some y ↔
    ∃ i, i≤j ∧ p t i j ∧ g t i j=y)

theorem Reverse.read (h : Reverse p g r) (x y : Tape α M D d) (b : B) :
    r (x++y) (headAt x)=some b ↔
      ∃ u v, x=u++v ∧ p (u++v++y) (headAt u) (headAt (u++v)) ∧
        g (u++v++y) (headAt u) (headAt (u++v))=b := by
  rw [h _ _ _ (by rw [head_advance];omega)]
  constructor
  · rintro ⟨i,lo,p,z⟩
    obtain ⟨u,v,rfl,rfl⟩ := split_letters x i lo
    exact ⟨u,v,rfl,p,z⟩
  · rintro ⟨u,v,rfl,p,z⟩
    exact ⟨_,by rw [head_advance];omega,p,z⟩

theorem retro (a : Arc p) (b : Arc g) (h : Reverse p g r) : Marked r := by
  obtain ⟨C,s⟩ := (a.two b Prod.mk).marks
  refine ⟨C.cuts,?_⟩
  have transfer {x y v w : Tape α M D d} (e : C.cuts.read x=C.cuts.read y)
      (f : C.cuts.read v=C.cuts.read w) (u : B)
      (k : r (x++v) (headAt x)=some u) : r (y++w) (headAt y)=some u := by
    obtain ⟨l,r,d,p,g⟩ := (h.read _ _ _).mp k
    obtain ⟨m,n,o,a,b⟩ := Capsule.relocate e d
    have pair := s a b (Capsule.unmark f)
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
