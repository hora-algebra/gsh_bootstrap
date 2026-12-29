module

public import GSH.Strip.Physical

@[expose] public section

/-! Near and distant marked branches. A directed address
can be interpreted even if more than one tested period
detects the same first mark. -/
set_option autoImplicit false
namespace GSH.Strip
open Mixed Mixed.Cold Mixed.Geom Mixed.Geom.Tape Mixed.PacketSpec Avoider Recall
open scoped Classical
noncomputable section
variable {A M V Y H E : Type} {T : Action A M V} {p : Param}
    {s : GSH.Sites.Scale} {g : RawScale} {R : Raw A g} {C : Code A M}
    {d L i j q r k z n : Nat} {F : Almanac T R s C L Y}
    {K : Dispatch.Service T p} {P : Pinning.Config E K.n K.τ}
    {S : Dispatch.Station K P} {t u : Tape A M Y g.d}
    {x y e : Int}
open Dispatch Mix.Residues
variable {step m w α β u₁ u₂ : Int} {a a' c c' : S.tag}
open Mix.Tiles Survey
variable {h : H} {f : High.Line A} {z₀ u₀ s₀ : Int}
variable {X : Type} {b len cap : Nat} {J : Survey.Reading F X}
    {v : Input A M X s g}

abbrev Point (s : GSH.Sites.Scale) (g : RawScale) (len : Nat) :=
  Fin (len+1) ⊕ Seed s g

theorem points : Listed (Point s g len) :=
  (Listed.fin _).sumType ((Listed.fin _).prod (Listed.fin _))

def route : Point s g len → Survey.Route s g
  | .inl k => ⟨none,k.val⟩
  | .inr y => ⟨some y,0⟩

def Near (v : Input A M X s g) (z : Fin (len+1)) :=
  (v.initial.seen z.val).2≠none ∧
  ∀ l : Nat, l<z.val → (v.initial.seen l).2=none

def Far (step : Int) (b : Nat) (v : Input A M X s g)
    (h : Seed s g) (α β : Int) :=
  h.1.val=b ∧ ∃ y a, v.all h.1 h.2=some y ∧ y.suffix=some a ∧
    step≤2*(y.width:Int) ∧ (y.literal 0).2≠none ∧ α=y.residue ∧ β=a.bare 0

def locate (len b : Nat) (step : Int) (v : Input A M X s g) :
    Option (Point s g len × Int × Int) :=
  if h : ∃ z : Fin (len+1), Near v z then
    some (.inl h.choose,h.choose.val,v.initial.bare h.choose.val)
  else if a : ∃ w : Seed s g × Int × Int, Far step b v w.1 w.2.1 w.2.2 then
    some (.inr a.choose.1,a.choose.2)
  else none

def priority (S : Dispatch.Station K P) (len b : Nat) (step w : Int)
    (give : Point s g len → H) (v : Input A M X s g) :=
  (locate len b step v).bind (fun j => decode S step w j.2.1 j.2.2 (give j.1))

theorem quiet (give : Point s g len → H)
    (direct : ∀ z : Fin (len+1), ¬Near v z)
    (lifted : ∀ y α β, ¬Far step b v y α β) :
    priority S len b step w give v=none := by
  unfold priority locate
  split
  next a => exact (direct _ a.choose_spec).elim
  split
  next a => exact (lifted _ _ _ a.choose_spec).elim
  rfl

end
end GSH.Strip
