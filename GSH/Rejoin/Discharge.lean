module

public import GSH.Rejoin.Message

@[expose] public section

/-! Uniform reduction of the translated effect to a shared
terminal decision, including the absence of a detection. -/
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


variable {G : Board K H Y g.d} {φ : H → H} {goal : Call p M V}

open Assimilation
variable {veto : Int → Prop} {key key' : P.J}
variable {mc mc' : Int}


theorem Joint.finish
    (h : Joint F B t u i i' j j' q r r' f f' c c' h₀ β β' y e e')
    (size : Stage F B W)
    (l : Environment F B table ν W t i j w b o)
    (l' : Environment F B table ν W u i' j' w' b' o')
    (joint : Joined F S t u i i' j j')
    (accept : Accepts F S (desk F B table ν) t u i i' goal)
    (flat : Ground F t i j y d) (flat' : Ground F u i' j' y d₁)
    (near : e'=0 ∨ γ.Q<q ∨ (j':Int)+300*B.Ys≤r')
    (agree : B.calls (send B.early c.seed) none (F.zeta t i) (some (reply F B t i r c))=
      B.calls (send B.early c.seed) none (F.zeta u i') (some (reply F B u i' r' c'))) :
    Settled F S (desk F B table ν) t u i i' j j' goal := by
  have read := h.compare l.script l'.script l.free l'.free agree
  exact settled h.meet.toSuffix joint flat flat' (accept _ read)
    (h.paths size joint.known.start joint.other.start l'.script l'.free near)

theorem Static.finish
    (st : Static F B t u i i' j j' h₀ β β' y)
    (size : Stage F B W)
    (l : Environment F B table ν W t i j w b o)
    (l' : Environment F B table ν W u i' j' w' b' o')
    (joint : Joined F S t u i i' j j')
    (accept : Accepts F S (desk F B table ν) t u i i' goal)
    (agree : ∀ {q r r' f f' c c'}, Joint F B t u i i' j j' q r r' f f' c c' h₀ β β' y 0 0 →
      B.calls (send B.early c.seed) none (F.zeta t i) (some (reply F B t i r c))=
      B.calls (send B.early c.seed) none (F.zeta u i') (some (reply F B u i' r' c'))) :
    Settled F S (desk F B table ν) t u i i' j j' goal := by
  have flat := st.old.base joint.known.size
  have flat' := st.new.base joint.other.size
  cases yes : tracks F B t i with
  | none =>
    have read := st.silence size yes l.free l'.free id
    exact settled st.meet.toSuffix joint flat flat' (accept _ read) (fun _ =>
      .inl ⟨noStart st.start size.toFits yes l.free,
        noStart st.start' size.toFits (st.vacant size yes) l'.free⟩)
  | some a =>
    obtain ⟨r,f,a₁⟩ := found st.start size.toFits yes
    obtain ⟨r',c',h⟩ := st.follows size a₁
    exact h.finish size l l' joint accept flat flat' (.inl rfl) (agree h)

end
end GSH.Rejoin
