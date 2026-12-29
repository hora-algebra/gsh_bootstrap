module

public import GSH.Inscription.Allocation

@[expose] public section

/-! In the simultaneous choice of the two numerical addresses,
the residue of the displacement is shared by all spare positions.
Fix it before committing to the high tag. -/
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

open Rightward HighPair GSH.Sites
variable {w' w'' rawTail rawPad : Word A} {o' o'' : Run A → Prior → Record D M V b Aux}
   {u' u'' : Program A M V D b Aux g.d} {θ : Nat} {raw : Trial.Cut A}
   {l r' : Nat} {p' : WellFormed L u'}

variable {angle : a₀.Point} {μ₁ : Inscription.Labels C₀ (X × a₀.Point)}


def Unified (J₀ : Instructions D M V) (i : Nat) (v : a₀.Point) :=
  ∀ l m e, D.placed (J₀.requests l) m e → a₀.unit (e-i)=v

theorem uniform
    (sel : Chosen (Bidding.catalog F₀ t₀).book a₀ path book intervals s.δ costs j q post)
    (cap : Bidding.Capacity p costs l₀ s)
    (D₀ : Dispatch.Clock D lamp₀) (anchors : Dispatch.Lists p)
    (miss : Nat → Prop) (input output : V) (action : HAction p M V)
    (place : Placed (F₀.actual t₀ p₀) p (path.time j) slack target span₀ turn) :
    ∃ job angle, Reserve F₀ t₀ p₀ path costs slack j q post anchors miss span₀ input output action
      D₀ turn target job ∧ Unified job (path.time j) angle := by
  let A₀ := F₀.actual t₀ p₀
  let req := Bidding.queried anchors F₀ t₀ miss (path.time j) target costs
  obtain ⟨names,h⟩ := sel.fields place.ranks A₀.metric place.large place.places.window
  obtain ⟨x₀,Z₀,u₀,t,op,cl,atCut⟩ :=
    req.ranges.simultaneous a₀ req.limited (path.time j) target
  obtain ⟨v,ok⟩ := Classical.axiomOfChoice
    (D.request t (path.time j) target req.back req.ahead req.past req.future)
  let job : Instructions D M V :=
    ⟨(⟨x₀,input,⟨Z₀,u₀,output,names,action⟩⟩,turn),v⟩
  have planned : job.For req path s.δ j q target post turn input output action := by
    refine ⟨⟨op,cl,fun l => (ok l).1,fun l => (ok l).2.1,?_⟩,h,rfl,rfl,rfl,rfl⟩
    intro l m c hit
    obtain ⟨e,rest⟩ := (ok l).2.2 m c hit
    exact ⟨(atCut c e).1,(atCut c e).2,rest⟩
  refine ⟨job,a₀.unit (t-path.time j),⟨place,planned,?_⟩,?_⟩
  · exact fun _ _ _ seats _ valid => Bidding.fitted_or sel cap seats planned valid
  intro l m c hit
  exact (a₀.unit_eq ..).mpr (Mix.Residues.congr_sub ((ok l).2.2 m c hit).1 rfl)

end
end GSH.Delivery
