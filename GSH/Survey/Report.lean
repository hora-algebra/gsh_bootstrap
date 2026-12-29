module

public import GSH.Survey.Reading

@[expose] public section

/-! Finite readings indexed by the onset and the period.
An additional regular test may inspect both ends of the
candidate interval. Only the bounded and modular values of
the length occur in the output. -/
set_option autoImplicit false
namespace GSH.Survey
open Mixed Mixed.Cold Mixed.Geom Mixed.Geom.Tape Mixed.PacketSpec Avoider Recall
open scoped Classical
noncomputable section
variable {A M V Y H E : Type} {T : Action A M V} {p : Param}
    {s : GSH.Sites.Scale} {g : RawScale} {R : Raw A g} {C : Code A M}
    {d L i j q r k z n : Nat} {F : Almanac T R s C L Y}
    {K : Dispatch.Service T p} {P : Pinning.Config E K.n K.τ}
    {S : Dispatch.Station K P} {t u : Tape A M Y g.d}
    {x y e : Int}
variable {b a : Nat}
variable {X : Type} {m : Int} {cap : Nat}

structure Report (A M X : Type) where
  width : Nat
  residue : Int
  suffix : Option (Pocket A M)
  literal : Int → Decorated A M
  entry : X

structure Input (A M X : Type) (s : GSH.Sites.Scale) (g : RawScale) where
  initial : Pocket A M
  all : Fin (s.R+1) → Fin g.d → Option (Report A M X)

structure Reading (F : Almanac T R s C L Y) (X : Type) where
  value : Nat → Nat → Tape A M Y g.d → Nat → Nat → X
  regular : ∀ b q, Arc (value b q)
  known : ∀ {p : Param} {K : Dispatch.Service T p} {E : Type}
      {P : Pinning.Config E K.n K.τ} {S : Dispatch.Station K P} {t u i b q r},
    F.SmoothCommon S t u i → Departure T R t i b q r →
      b≤s.R → 0<q → q≤g.d → value b q t i r=value b q u i r

variable (F : Almanac T R s C L Y)

def allowed (n : Nat) (t : Tape A M Y g.d) (r : Nat) :=
  if blocked F t r then none else some (pocket F n t r)

theorem allowed_marked (n : Nat) : Marked (allowed F n) :=
  (checked F).current.two (pocket_marked F n)
    (fun z x => if z then none else some x)

theorem residue (pos : 0<m) :
    Arc (fun (_ : Tape A M Y d) i j => ((j-i:Nat):Int)%m) := by
  apply ((Marked.position pos).left.two (Marked.position pos).right
    (fun i j => (j-i)%m)).congr
  intro t i j h _
  rw [Int.ofNat_sub h]
  exact Mix.Residues.congr_sub (Int.emod_emod _ _) (Int.emod_emod _ _)

end
end GSH.Survey
