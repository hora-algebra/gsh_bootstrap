module

public import GSH.Rejoin.Rename

@[expose] public section

/-! Coincidence of unshifted observation intervals including
the absence case. -/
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


structure Static (F : Almanac T R s C L Y) (B : Circuit γ C₀ N)
    (t u : Tape A M Y g.d) (i i' j j' : Nat) (h₀ : S.tag) (β β' y : Int) : Prop where
  start : F.highOK S t i
  start' : F.highOK S u i'
  old : Facing F B t i j h₀ β y 0
  new : Facing F B u i' j' h₀ β' y 0
  right : S.F.R h₀ y
  meet : Boundary.Close F t u j j'

namespace Static
variable (h : Static F B t u i i' j j' h₀ β β' y)
include h

theorem symm : Static F B u t i' i j' j h₀ β' β y :=
  ⟨h.start',h.start,h.new,h.old,h.right,Rejoin.symm h.meet⟩

theorem reach : (F.chart t).scalar i+j'=(F.chart u).scalar i'+j := by
  have := h.old.offset
  have := h.new.offset
  omega

theorem follows (size : Stage F B W) (a₁ : Finding F B t i r q f c) :
    ∃ r' c', Joint F B t u i i' j j' q r r' f (shift f ((j:Int)-j')) c c'
      h₀ β β' y 0 0 := by
  have v := h.old.before size a₁
  have := B.size
  let d := r-j+j'
  have e : r+j'=d+j := by unfold d;omega
  have d₁ := h.reach
  have d₂ := Startup.scalar F t i
  have d₃ := Startup.scalar F u i'
  have d₄ := h.old.point
  have d₅ := h.old.width
  have := size.lag
  have look : B.look (line R.letter (letters u)) (plainAt T R u)
      i' (F.zeta u i') a₁.tone (shift f ((j:Int)-j')) d :=
    h.meet.toSuffix.sight
      (x:=i+(F.zeta t i:Int)+B.reach) (r₀:=r) (by omega) (by omega)
      (by omega) (by omega) a₁.look
  have hit : Detect F B u i' d q (shift f ((j:Int)-j')) := by
    have a := size.toFits.look_iff.mp look
    change Detect F B u i' d (q:Int).toNat _ at a
    rwa [Int.toNat_natCast] at a
  obtain ⟨u₀,probe'⟩ := Startup.finding h.start' size.toFits hit
  refine ⟨d,u₀,a₁,probe',h.old,h.new,h.right,h.meet,e,?_,v,?_⟩
  · funext p
    unfold shift
    congr 1
    omega
  · unfold Startup.span
    omega

theorem vacant (size : Stage F B W) (notHere : tracks F B t i=none) :
    tracks F B u i'=none := by
  cases eq : tracks F B u i' with
  | none => rfl
  | some v =>
    obtain ⟨_,_,a₁⟩ := Startup.found h.start' size.toFits eq
    obtain ⟨_,_,x⟩ := h.symm.follows size a₁
    rw [x.second.chosen] at notHere
    contradiction

theorem silence (size : Stage F B W) (notHere : tracks F B t i=none)
    (free : ((desk F B table ν).calls t i).mark=none)
    (free' : ((desk F B table ν).calls u i').mark=none)
    (φ : Point s g B.early → Point s g B.early) :
    ((desk F B table ν).calls u i').redirect (some ∘ φ)=(desk F B table ν).calls t i := by
  rw [no_detection h.start size.toFits notHere,
    no_detection h.start' size.toFits (h.vacant size notHere)]
  rw [desk_mark] at free free'
  rw [free,free']
  rfl

end Static

end
end GSH.Rejoin
