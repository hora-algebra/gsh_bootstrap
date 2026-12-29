module

public import GSH.Service.Threshold
public import GSH.Mixed.Around

@[expose] public section

/-!
The first site has to be available by the ordinary visit.
Checking this before presenting a proposal also handles
failure at an incomplete final search.
-/
set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Geom.Tape Avoider Dispatch PacketSpec
open scoped Classical
noncomputable section
variable {A M V H Y E : Type} {T : Action A M V} {p : Param}
    {s : GSH.Sites.Scale} {g : RawScale} {R : Raw A g}
    {C : Code A M} {L : Nat}
    {K : Dispatch.Service T p} {P : Pinning.Config E K.n K.τ}
variable (F : Almanac T R s C L Y) (S : Station K P)
namespace Almanac
variable (B : Board K H Y g.d)
    {t t' : Tape A M Y g.d} {i j a : Nat}

def okHigh (t : Tape A M Y g.d) (i : Nat) :=
  F.highOK S t i ∧ F.firstAt S B t i≤(F.line t).next i

theorem le_visit (ok : F.okHigh S B t i) : F.firstAt S B t i<(F.line t).bound :=
  Nat.lt_of_le_of_lt ok.2 ok.1.2.2.2.1

theorem reaches_first (ok : F.okHigh S B t i) :
    F.requestAt S B t i≤F.firstAt S B t i := by
  have u : min (F.requestAt S B t i) (F.line t).bound≤F.firstAt S B t i :=
    (GSH.Recall.search _ _ _).lower
  have := F.le_visit S B ok
  omega

theorem arc_entry :
    Arc (fun t i j => F.okHigh S B t i ∧ F.firstAt S B t i=j) := by
  apply (((F.valid_high S B).left.two (F.arc_first S B) And).two
    (F.cold.successor.between Arc.positive) (fun a b => a ∧ ¬b)).iff
  intro t i j _ _
  constructor
  · rintro ⟨⟨h,_,_,rfl⟩,no⟩
    exact ⟨⟨h,Nat.le_of_not_gt (fun bad =>
      no ⟨_,Nat.le_of_lt ((F.line t).next_adv i),Nat.le_of_lt bad,
        ⟨h.1,h.2.2.2.1,rfl⟩,bad⟩)⟩,rfl⟩
  · rintro ⟨h,rfl⟩
    refine ⟨⟨h.1,h.1.1,F.le_visit S B h,rfl⟩,?_⟩
    rintro ⟨a,_,_,⟨_,_,rfl⟩,e⟩
    exact Nat.not_lt_of_le h.2 e

theorem first_bounds (ok : F.okHigh S B t i) :
    i≤F.firstAt S B t i ∧ F.firstAt S B t i≤headAt t :=
  ⟨Nat.le_trans (F.threshold_forward S B t i) (F.reaches_first S B ok),
    F.inside ok.1.1 (F.le_visit S B ok)⟩

theorem marked_okHigh : Marked (F.okHigh S B) := by
  have h := (F.arc_entry S B).after
  apply h.raw.iff
  intro x y
  constructor
  · rintro ⟨_,_,_,a,_⟩;exact a
  · intro a
    have ⟨lo,hi⟩ := F.first_bounds S B a
    exact ⟨_,lo,hi,a,rfl⟩

def readFirst {J : Type} (v : Tape A M Y g.d → Nat → J) (t : Tape A M Y g.d) (i : Nat) :=
  if F.okHigh S B t i then some (v t (F.firstAt S B t i)) else none

theorem read_marked {J : Type} {v : Tape A M Y g.d → Nat → J} (h : Marked v) :
    Marked (F.readFirst S B v) := by
  apply Marked.dynamic (F.arc_entry S B) h.right
  intro t i y _
  rw [readFirst]
  constructor
  · split
    next ok =>
      intro e
      have ⟨l,r⟩ := F.first_bounds S B ok
      exact ⟨_,l,r,⟨ok,rfl⟩,Option.some.inj e⟩
    simp
  · rintro ⟨_,_,_,⟨ok,rfl⟩,e⟩
    rw [ite_eq_left ok];exact congrArg some e

end Almanac
end
end GSH.Mixed.Cold
