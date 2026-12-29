module

public import GSH.Mixed.Geom.Fulfilled
public import GSH.Mixed.Geom.StripGuard
public import GSH.Startup.Desk
public import GSH.Mixed.Geom.TrialBare
public import GSH.Inscription.Results

@[expose] public section

set_option autoImplicit false
namespace GSH.Delivery
open GSH.Startup GSH.Rejoin GSH.Return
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
open GSH.Survey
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
variable {window origin : Nat} {proof : WellFormed L t} {G : Run A}
    {later₀ : Int} {P₀ : Pins W}

variable {family : High.Family K.n} {tag : S.tag} {lamp₀ : Orbit.Factors γ}
  {D₀ : Dispatch.Clock D lamp₀} {C₁ : Wiring.Harness C₀ π}
  {C₂ : Type} {cmd : Station.Calls p M V C₂ K.n} {J₀ : Instructions D M V}
  {display : Int → Prop} {screen : Grid} {sample : Option (Terminal.Survey A)}

open Incidence
variable {Aux : Type}
    {F₀ : Almanac T R s C L (Record D M V b Aux)}
    {t₀ : Program A M V D b Aux g.d} {o₀ : Run A → Prior → Record D M V b Aux}
    {p₀ : WellFormed L t₀} {span₀ : Nat → Prop} {name : Dispatch.Call p M V}
    {slot : Fin l₀} {z₀ k₀ : Int} {role : Physical.Role K.n} {assign : S.tag → Int → Int → Z}

variable {anchors : Dispatch.Lists p} {miss : Nat → Prop} {turn : Bool}
    {target costs slack : Nat} {Q : Fin l₀ → Int → Prop} {bit₀ : Bool}

variable {len₀ : Nat} {Q₀ : Type} {path : Path (F₀.line t₀)}
    {book : GSH.Control.Book Q₀} {post : Option Nat} {intervals : Intervals len₀}
    {input output : V} {action : HAction p M V}
    {asks : Dispatch.Call p M V → Fin l₀ → Int → Prop}


variable {X : Type} {μ : Inscription.Labels C₀ X} {ξ : X} {h₀ : S.tag}
    {table₀ : Record D M V b Aux → GSH.Intervals.Table s S}
    {seat : Seated W F₀ B} {a' b' i' j' : Nat}
open Assimilation

theorem unobstructed (lane : InLane (F.actual t proof) W w o window origin i)
    (size : Fits F B) (table : Y → Intervals.Table s S) (ν : Int) :
    ((desk F B table ν).calls t i).mark=none := by
  have bounds := lane.bounds
  change _ ∧ _ ∧ i+9*g.G≤headAt t at bounds
  have size₀ := lane.size_bound
  have := g.big
  have := g.thick
  have := g.positive
  have := size.width
  have := Periods.limits S
  rw [desk_mark]
  unfold focus Startup.scan
  apply Strip.missing (by unfold radius;omega) (by omega)
  intro r h
  rcases h with ⟨lo,hi,_,mark⟩ | ⟨_,q,pos,small,far⟩
  · exact mark.1 (lane.corridor.silent lane.text (by omega) (by omega))
  have u := g.room
  rw [Nat.mul_assoc] at u
  have sub : Corridor R w origin (window+20*g.G) := by
    refine ⟨lane.corridor.1,?_⟩
    intro l h
    have := lane.band
    rcases lane.corridor.2 l h with v|v
    · exact .inl (by omega)
    exact .inr v
  have bare := (Trial.high_bare lane.offer).inside (show window≤origin by
    have := lane.band;omega) (Nat.le_refl _)
  have high := far_inside (sub.straight lane.text) lane.text bare
    (by rw [Nat.mul_assoc]; have := lane.band;omega) (Nat.le_of_eq lane.atSite.symm) far.dep pos small
  have := far.dep.size
  exact far.mark (lane.corridor.silent lane.text (by omega) high)

end
end GSH.Delivery
