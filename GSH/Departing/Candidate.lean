module

public import GSH.Departing.Contrast

@[expose] public section

/-! The actual position of a large-period terminal is on the
bounded candidate list, including a change to another large period. -/
set_option autoImplicit false
namespace GSH.Departing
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


variable {G : Board K H Y g.d} {φ : H → H} {goal : Call p M V}

open Assimilation
variable {veto : Int → Prop} {key key' : P.J}
variable {mc mc' : Int}


open Rejoin Terminal.Circuit Wiring CountClock
variable {ℓ₀ ℓ₁ tail₀ tail₁ pad₀ pad₁ m₀ m₁ : Int} {v₀ v₁ v₂ : N.Arm} {a₂ a₃ a₄ : H}

open Necklaces
variable {G₀ : Run A} {later₀ : Int} {θ : Nat}

variable {σ : Pitch π} {ω : Int}

namespace View
variable (h : View F B C₁ t i j ρ r q f c h₀ β e α ℓ₀ a₂ v₀)
include h

theorem switched (size : Stage F B W)
    (yes : (reply F B t i r c).later=true)
    (large : γ.Q<ρ.q)
    (b : (r:Int)-j<10*B.Ys)
    (z : Circuit.Sight (line R.letter (letters t)) (plainAt T R t) j (10*B.Ys) σ f' ω)
    (big : γ.Q<σ.q) (ok : γ.allowed σ.q f' j α') :
    cuts γ (reply F B t i r c) π.d (j-r) := by
  have k := h.actual size yes
  obtain ⟨_,_,_,l⟩ := k.selected_color large
  obtain ⟨ne,low⟩ := h.brief size z b
  have := ρ.size;have := σ.size
  have := h.passed
  apply Terminal.changed (g:=shift f' r) (b:=α') l _ k.size (by omega) _ _ _ big
  · exact (γ.allowed_shift z.least _).mpr (by rw [show (r:Int)+(j-r)=j by omega];exact ok)
  · rw [k.time.1,h.found.period]
    exact Orbit.primitive k.cycle _
  · intro x l₀ h₀
    rw [h.found.read x (by omega) (by have := σ.pos;omega),h.found.period]
    exact (h.sight size).word _ (by omega) (by omega)
  · refine ⟨Orbit.primitive z.least _,σ.size,?_⟩
    intro x l₀ h₀
    rw [h.found.read x (by omega) (by omega)]
    have := z.long;have := B.wide
    exact z.word _ (by omega) (by omega)
  · rw [h.found.period]
    intro eq
    apply ne
    funext x
    have := congrFun eq (x-r)
    unfold shift at this
    rwa [show (r:Int)+(x-r)=x by omega] at this

theorem candidate (size : Stage F B W)
    (yes : (reply F B t i r c).later=true)
    (a : Contrast F B t j r h₁) (large : γ.Q<ρ.q) :
    cuts γ (reply F B t i r c) π.d (j-r) := by
  have easy := (h.actual size yes).finalCuts large (Int.ofNat_le.mpr h.passed)
  rcases a with ⟨_,op,_⟩|⟨b,σ,f',ω,z,code⟩
  · exact easy (by have := h.largeEnds size large op;have := γ.qp;omega)
  rcases code with ⟨s₁,_⟩|⟨big,_,α',ok⟩
  · exact easy (by have := (h.brief size z b).2;have := s₁.small;omega)
  · exact h.switched size yes large b z big ok

theorem far (size : Stage F B W)
    (yes : (reply F B t i r c).later=true)
    (a : Contrast F B t j r h₁) (large : γ.Q<ρ.q)
    (seen : Circuit.Receiver S (F.grid t) j h₁ y) :
    B.Far (reply F B t i r c) (F.zeta t i) h₀ (S.east h₁) (j-r) := by
  have hit := h.candidate size yes a large
  exact (h.actual size yes).far large (size.digit _ _)
    ⟨size.reach,by have := size.scale;have := size.short;omega⟩
    hit (h.right size yes (by have k := hit.1;omega) seen)

end View

end
end GSH.Departing
