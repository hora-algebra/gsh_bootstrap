module

public import GSH.Meetings.Roles
public import GSH.Mixed.Taken

@[expose] public section

set_option autoImplicit false
namespace GSH.Settling
open GSH.Delivery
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

open Rightward HighPair GSH.Sites
variable {w' w'' rawTail rawPad : Word A} {o' o'' : Run A → Prior → Record D M V b Aux}
   {u' u'' : Program A M V D b Aux g.d} {θ : Nat} {raw : Trial.Cut A}
   {l r' : Nat} {p' : WellFormed L u'}

variable {angle : a₀.Point} {μ₁ : Inscription.Labels C₀ (X × a₀.Point)}

variable {h₁ : S.tag}

variable {G₂ : Board K H Y g.d} {q' r₁ x₀ x₁ y₀ y₁ : Nat}
    {goal : Call p M V} {req : Pay.Goal} {msg : HName p} {past : In p V} {ahead : Out p M V}

/-- Transfer the visible option and the target addressed by it.
The rank is read from the common part of the two lines. -/
theorem move_name (h : Boundary.Suffix F t u j j') (θ : Nat)
    (v : (F.line t).Visible s.δ ((F.line t).pick (GSH.Sites.front s j θ)) (j+i)) :
    (F.line u).Visible s.δ ((F.line u).pick (GSH.Sites.front s j' θ)) (j'+i) ∧
    (F.line t).slot s.δ ((F.line t).pick (GSH.Sites.front s j θ)) (j+i)=
      (F.line u).slot s.δ ((F.line u).pick (GSH.Sites.front s j' θ)) (j'+i) ∧
    ∀ (q : Nat) (req : Pay.Goal), req.points (F.line t) s.δ (j+i) False (j+q) →
      req.points (F.line u) s.δ (j'+i) False (j'+q) := by
  let d := s.δ+400*s.R+θ
  have e : ∀ k, GSH.Sites.front s k θ=k+d := fun k => by unfold GSH.Sites.front d;omega
  rw [e] at v
  rw [e,e]
  let X := F.actual t h.ha
  let Y := F.actual u h.hb
  have right : (X.line.suffix j).Right (Y.line.suffix j') d := h.right (by unfold d;omega)
  have left : j≤X.stop := h.shield.left
  have other : j'≤Y.stop := h.shield.right
  have seen : ReadAt X j d i := v
  have past := read_on_right right left other seen
  refine ⟨past,rank_on_right right left other seen,?_⟩
  intro q req a
  cases req with
  | terminal => exact a.2.elim
  | orbit n =>
    have z : (F.line t).chart.step (j+i) n+j'=(F.line u).chart.step (j'+i) n+j :=
      steps_on_right right left other seen n
    have s : (F.line t).bound+j'=(F.line u).bound+j := h.shield.stop
    obtain ⟨live,_,tgt⟩ := a
    exact ⟨by omega,past.valid,by omega⟩
  | general n k =>
    exact ⟨past.valid,name_on_right right left other seen a.2⟩

end
end GSH.Settling
