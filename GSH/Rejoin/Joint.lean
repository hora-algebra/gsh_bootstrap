module

public import GSH.Rejoin.Facing

@[expose] public section

set_option autoImplicit false
namespace GSH.Rejoin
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
open GSH.Survey GSH.Startup
variable {area : Nat} {W : Control R} {w : Word A} {o : Run A → Prior → Y}
    {U : Panel W w T t}
open Dispatch Terminal
variable {J I Z : Type} {a₀ : Beacon.Tables p} {l₀ c₀ : Nat}
    {D : Beacon.Ports a₀ l₀} {γ : Orbit.Lamp A}
    {C₀ : Necklaces.Equipment S D γ.Q} {π : CountClock.Plan J H S.tag}
    {N : CountClock.Machine π I Z c₀} {B : Circuit γ C₀ N} {ρ : CountClock.Pitch π}
    {j₀ u₀ : Int} {E₀ : Terminal.Early γ C₀}
variable {ν : Int} {f : High.Line A} {table : Y → Intervals.Table s S}
variable {c : Sample A M Y s g} {v : Terminal.Survey A}
open Mix.Tiles
open High Mix.Period
variable {C₁ : Wiring.Harness C₀ π} {h₀ h₁ : S.tag} {opt : Option S.tag}
  {β x₁ x₂ : Int} {family : High.Family K.n}

variable {b₀ n₂ : Nat} {ha : WellFormed L t} {P₀ : Pins W}
    {ι : Type}

variable {d₁ i' j' q' r' n' a' b' n₁ k₁ k₂ : Nat}
  {w' : Word A} {o' : Run A → Prior → Y} {hb : WellFormed L u}
  {v' : Terminal.Survey A} {c' : Sample A M Y s g}
  {f' : High.Line A} {x' y' z₁ z₂ β' : Int}
variable {e' : Int} {α α' : Int}

structure Joint (F : Almanac T R s C L Y) (B : Circuit γ C₀ N) (t u : Tape A M Y g.d)
    (i i' j j' q r r' : Nat) (f f' : High.Line A) (c c' : Sample A M Y s g)
    (h₀ : S.tag) (β β' y e e' : Int) : Prop where
  first : Finding F B t i r q f c
  second : Finding F B u i' r' q f' c'
  old : Facing F B t i j h₀ β y e
  new : Facing F B u i' j' h₀ β' y e'
  right : S.F.R h₀ y
  meet : Boundary.Close F t u j j'
  last : r+j'=r'+j
  phase : shift f r=shift f' r'
  late : (j:Int)+4*B.Ys≤r
  enabled : (B.step≤2*(span F t i r-B.reach) ↔ B.step≤2*(span F u i' r'-B.reach))

namespace Joint
variable (h : Joint F B t u i i' j j' q r r' f f' c c' h₀ β β' y e e')
include h

theorem gap : (r:Int)-j=(r':Int)-j' := by have := h.last;omega

theorem different : span F t i r-e*B.step=span F u i' r'-e'*B.step := by
  have := h.old.offset
  have := h.new.offset
  have := h.gap
  unfold Startup.span
  omega

theorem same : Circuit.Shared π.d (reply F B t i r c) (reply F B u i' r' c') := by
  have a : (reply F B t i r c).q=q := h.first.shared.count
  have b : (reply F B u i' r' c').q=q := h.second.shared.count
  refine ⟨a.trans b.symm,h.first.period.trans (h.phase.trans h.second.period.symm),?_⟩
  intro x l v
  have := h.late
  have := B.wide
  have := B.size
  have := h.last
  rw [h.first.read _ l v,h.second.read _ l v]
  exact h.meet.toSuffix.reads (x:=r+x) (x':=r'+x) (by omega) (by omega)

theorem switch (size : Stage F B W) :
    (reply F B t i r c).later=(reply F B u i' r' c').later := by
  have := size.wide
  have := size.step
  have := h.last
  have := h.enabled
  have long : j+200*s.R≤r := by
    have := h.late
    have := h.first.fits.reach
    have := B.size
    have lag : 200*(s.R:Int)≤4*B.Ys := by have := size.wide;omega
    omega
  have stable : Survey.blocked F t r ↔ Survey.blocked F u r' :=
    ⟨blocked h.meet long h.last,blocked (symm h.meet) (by omega) h.last.symm⟩
  apply Bool.eq_iff_iff.mpr
  rw [h.first.later,h.second.later,stable]
  exact and_congr_right fun _ => by have := h.enabled;unfold Startup.span at *;omega

theorem openSeal (size : Stage F B W) (yes : (reply F B t i r c).later=true) :
    Circuit.Exposed S π.d (reply F B t i r c) (reply F B u i' r' c') (β+y) (β'+y) := by
  rw [h.old.sum,h.new.sum]
  have v := h.switch size
  have y₁ := v.symm.trans yes
  refine Circuit.bare_exposure h.same v h.old.left h.new.left h.right
    (fun _ n => h.old.relative size h.first h.second h.new h.right h.meet.toSuffix
      (Or.inl n)) ?_ h.old.sum h.new.sum
  intro x lo hi
  rw [h.first.bare yes lo hi,h.second.bare y₁ lo hi]
  have := h.late
  have := h.last
  have := B.wide
  have := size.delay
  have := B.size
  exact bare h.meet.toSuffix (by omega) (by omega)

end Joint

end
end GSH.Rejoin
