module

public import GSH.Boundary.Right

@[expose] public section

/-! The special data on a support crossing the seam need only
identify a forced output and its position for the next visit. -/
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


def Due (U : Panel W w T t) :=
  U.frame.kind.right=true ∧ U.frame.kind.hard=false

theorem Due.active (a : Due U) : U.frame.kind≠.passive := by
  intro e
  have b := a.1
  rw [e] at b
  contradiction

def CentralEnd (P₀ : Pins W) (w : Word A) (o : Run A → Prior → Y)
    (t : Tape A M Y g.d) (a b j : Nat) :=
  ∃ U : Panel W w T t, U.Actual o ∧ Crossing P₀ U a b ∧ Due U ∧ U.stop=W.coord w b+j

def Ends (W : Control R) (w : Word A) (o : Run A → Prior → Y)
    (t : Tape A M Y g.d) (b j : Nat) :=
  ∃ U : Panel W w T t, U.Actual o ∧ Due U ∧ U.stop=W.coord w b+j

theorem match_end
    (h : TwinSuffix T W w w' b bb o o' A₀.text u)
    (high : HighOrigin P₀ w o A₀ n a b n₂ i)
    (central : ∀ j, CentralEnd (T:=T) P₀ w o A₀.text a b j →
      CentralEnd (T:=T) P₀ w' o' u aa bb j)
    (live : 0<j) (here : Ends (T:=T) W w o A₀.text b j) :
    Ends (T:=T) W w' o' u bb j := by
  obtain ⟨U,act,due,endAt⟩ := here
  rcases high.classify act due.active with early|after|across
  · have near : U.date≤b := by
      have := U.point
      have := U.geometry
      have := high.high.ordered
      omega
    have h := (W.coord_mono w near).1
    rw [act.coords.2.2] at h
    omega
  · obtain ⟨V',v,copy⟩ := h.panels act after
    refine ⟨V',v,?_,by have := copy.stop;omega⟩
    rwa [Due,←copy.bits]
  obtain ⟨V',v,_,d,r⟩ := central j ⟨U,act,across,due,endAt⟩
  exact ⟨V',v,d,r⟩

theorem origin
    (text : A₀.text=W.project w T o)
    (late : 110*s.R≤j) (z : Port A₀.text (W.coord w b+j)) (forced : z.forced) :
    ∃ i, 0<i ∧ Ends (T:=T) W w o A₀.text b i ∧ i≤j ∧ j≤i+10*g.d := by
  obtain ⟨U,act,rec⟩ := from_actual (A:=A₀) text z
  have := A₀.space.facts
  have := z.lower
  have := z.upper
  have := rec.atStop
  refine ⟨U.stop-W.coord w b,by omega,⟨U,act,?_,by omega⟩,by omega,by omega⟩
  unfold Port.forced at forced
  rwa [Due,←rec.status]

theorem port
    (endAt : Ends (T:=T) W w o t b i) (lo : i≤j) (hi : j≤i+10*g.d) :
    ∃ z : Port t (W.coord w b+j), z.forced := by
  obtain ⟨U,_,due,k⟩ := endAt
  exact ⟨⟨U.stop,U.frame.kind,U.frame.endTrim,U.data,U.rest,U.output,due.active,
    by omega,by omega⟩,due⟩

end
end GSH.Boundary
