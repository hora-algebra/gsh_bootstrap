module

public import GSH.Mainstay.Ends

@[expose] public section

/-!
The literal frames agree except for an eventually periodic
power in the interior. The tolerance is expressed in copies,
and every endpoint symbol is exactly preserved.
-/
set_option autoImplicit false
namespace GSH.Fixture
open Mixed Mixed.Geom Avoider
variable {A M V D : Type} {g : RawScale} {R : Raw A g} {K : Control R}
    {a b i j d : Nat} {F G H : Run A} {u v : Word A} {p q : Geom.Prior}
    {T : Action A M V}


structure SameFrame (period transient : Nat) (x y : Geom.Frame A M D d) : Prop where
  fields : {x with copies := y.copies}=y
  length : x.copies=y.copies ∨ (transient≤x.copies ∧ transient≤y.copies)
  residue : x.copies%period=y.copies%period


namespace AlignedTail
variable (h : AlignedTail K u v a b F G)
include h

variable (rule : Controls K d (F.plan K u p) (G.plan K v q))
include rule

theorem frame (stable : Geom.Stable T K) {x y : D} (same : x=y) :
    {F.frame K u p T x with copies := (G.frame K v q T y).copies}=G.frame K v q T y := by
  have i : F.entry R p=G.entry R q := rule.left
  have t : K.kind (F.count R)=K.kind (G.count R) := rule.flags
  have j : F.count R-(F.plan K u p).v K=G.count R-(G.plan K v q).v K :=
    rule.displacement
  simp only [Run.frame,h.pair.period,h.phase,i,t,j,h.initial rule stable,h.terminal rule stable,
    rule.preliminary.2.2,same]

theorem present (stable : Geom.Stable T K) {x y : D} (same : x=y)
    (div : d∣g.period) (modular : F.count R%d=G.count R%d) :
    SameFrame d (d-6*g.d) (F.frame K u p T x) (G.frame K v q T y) :=
  ⟨h.frame rule stable same,rule.length,rule.modulus div modular⟩

end AlignedTail
end GSH.Fixture

