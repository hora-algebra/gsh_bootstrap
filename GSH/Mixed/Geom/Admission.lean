module

public import GSH.Mixed.Geom.Reservation

@[expose] public section

/-! Each new job is chosen after fixing the actual unexposed set. -/
set_option autoImplicit false
namespace GSH.Startup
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
    {input output : V} {action : HAction p M V} {seat : Seated W F₀ B}
    {asks : Dispatch.Call p M V → Fin l₀ → Int → Prop}


namespace Allowance
variable (fee : Allowance B W s costs slack)
    (sel : Chosen (Bidding.catalog F₀ t₀).book a₀ path book intervals s.δ costs j q post)
include fee sel


theorem near (clock : Dispatch.Clock D lamp₀) (anchors : Dispatch.Lists p)
    (miss : Nat → Prop) (input output : V) (action : HAction p M V) :
    ∃ turn target job, Reserve F₀ t₀ p₀ path costs slack j q post anchors miss
      (nearSpan S (path.time j)) input output action clock turn target job := by
  obtain ⟨turn,target,placed⟩ :=
    sel.ordinary (A:=F₀.actual t₀ p₀) fee.ranks fee.large fee.limit
  obtain ⟨job,plan,off⟩ := Bidding.offers sel fee.cap placed clock anchors miss input output action
  exact ⟨turn,target,job,placed,plan,off⟩

theorem deep (land : Landing F₀ B W w t₀ origin (path.time j) y ρ f r G)
    (clock : Dispatch.Clock D lamp₀) (anchors : Dispatch.Lists p)
    (miss : Nat → Prop) (input output : V) (action : HAction p M V) :
    ∃ turn target job, Reserve F₀ t₀ p₀ path costs slack j q post anchors miss
      (deepSpan s y r) input output action clock turn target job := by
  have onset := land.span fee.depth
  obtain ⟨turn,target,placed⟩ := sel.shifted (A:=F₀.actual t₀ p₀) fee.ranks fee.large
    fee.tiny land.low onset.1 onset.2
  obtain ⟨job,plan,off⟩ := Bidding.offers sel fee.cap placed clock anchors miss input output action
  exact ⟨turn,target,job,placed,plan,off⟩

end Allowance

def extraMask (W : Control R) (w : Word A)
    (o₀ : Run A → Prior → Record D M V b Aux) (T : Action A M V)
    (t₀ : Program A M V D b Aux g.d) (origin : Nat) (G : Run A) :=
  Bidding.unresolved W w o₀ T t₀ (fun v => v.hi<origin)
    (fun v => origin<v.lo ∧ v≠G)

def liftedMask (W : Control R) (w : Word A)
    (o₀ : Run A → Prior → Record D M V b Aux) (T : Action A M V)
    (t₀ : Program A M V D b Aux g.d) (G : Run A) :=
  Bidding.unresolved W w o₀ T t₀ (fun v => v.Before G) (fun v => G.Before v)

end
end GSH.Startup
