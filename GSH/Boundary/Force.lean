module

public import GSH.Boundary.Hidden

@[expose] public section

set_option autoImplicit false
namespace GSH.Boundary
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

open Mix.Period High
variable {a b a' b' i' j' n₂ : Nat} {w w' : Word A}
    {W : Control R} {o o' : Run A → Prior → Y} {P₀ : Pins W}
    {A₀ : Timeline T R s C L Y} {x₀ : A}
open Mix.Tiles
variable {F' : Almanac T R s C L Y}
    {A₁ : Timeline T R s C L Y}
    {ha : WellFormed L t} {hb : WellFormed L u}
    {α β : Int} {p₁ p₂ c c' : Nat}

variable {U : Panel W w T t} {U' : Panel W w' T u}
    {aa bb nn n₁ i₁ : Nat}


def Forward (A₀ A₁ : Timeline T R s C L Y) (a b : Nat) :=
  ∀ j, 110*s.R≤j → ∀ z : Port A₀.text (a+j), z.forced →
    ∃ z' : Port A₁.text (b+j), z'.forced

theorem forward
    (h : TwinSuffix T W w w' b bb o o' A₀.text A₁.text)
    (high : HighOrigin P₀ w o A₀ n a b n₂ i)
    (central : ∀ j, CentralEnd (T:=T) P₀ w o A₀.text a b j →
      CentralEnd (T:=T) P₀ w' o' A₁.text aa bb j) :
    Forward A₀ A₁ (W.coord w b) (W.coord w' bb) := by
  intro j v z y
  obtain ⟨d,pos,e,lo,hi⟩ := origin (A₀:=A₀) h.left.text v z y
  exact port (match_end h high central pos e) lo hi

namespace Forward
variable (assured : Forward A₀ A₁ a b)
include assured

theorem compulsory (shield : Shield A₀ A₁ a b) (late : 140*s.R≤j)
    (live : A₀.chart.compulsory (a+j)) :
    A₁.chart.compulsory (b+j) := by
  change Tape.compulsory T R s A₀.text _ at live
  obtain ⟨k,h,e,z,due⟩ := live
  have bound := adjust_close T R s A₀.text k
  have := A₀.space.facts
  have pos : 110*s.R≤k-a := by omega
  generalize hr : k-a=m
  have e₁ : k=a+m := by omega
  subst k
  obtain ⟨z',q⟩ := assured m (by omega) z due
  have b' := shield.toParallel.broken (i:=m) (by omega) h
  have u := shield.adjust (i:=m) (by omega) h
  exact ⟨b+m,b',by omega,z',q⟩

theorem post (shield : Shield A₀ A₁ a b) (late : s.δ+200*s.R≤j)
    (live : (A₀.line.suffix a).post j) : (A₁.line.suffix b).post j := by
  change A₀.line.post (a+j) at live
  change A₁.line.post (b+j)
  rw [A₀.post] at live
  obtain ⟨c,act,e⟩ := live
  unfold GSH.Sites.place at e
  have left : c=a+(c-a) := by omega
  rw [left] at act
  exact (A₁.post _).mpr ⟨_,assured.compulsory shield (by omega) act,
    by unfold GSH.Sites.place;omega⟩

end Forward

structure Close (F : Almanac T R s C L Y) (t u : Tape A M Y g.d) (a b : Nat) : Prop
    extends Suffix F t u a b where
  early : Forward (F.actual t ha) (F.actual u hb) a b
  later : Forward (F.actual u hb) (F.actual t ha) b a

namespace Close
variable (h : Close F t u a b)
include h

theorem post (late : s.δ+200*s.R≤j) :
    ((F.line t).suffix a).post j=((F.line u).suffix b).post j :=
  Bool.eq_iff_iff.mpr ⟨h.early.post h.shield late,h.later.post h.shield.symm late⟩

theorem receive (late : s.δ+200*s.R≤j) :
    ((F.line t).suffix a).receiveAt j=((F.line u).suffix b).receiveAt j := by
  apply (h.toSuffix.right late).receive
  intro inside
  have h₁ : min j ((F.line t).suffix a).bound≤((F.line t).suffix a).pick j := (search _ _ _).lower
  exact h.post (by omega)

end Close

end
end GSH.Boundary
