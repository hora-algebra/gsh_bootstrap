module

public import GSH.Settling.Across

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

/-- A high request with its actual first rank, address and
affine payment before the chronological tests. -/
structure Authorized (F : Almanac T R s C L Y) (S : Station K P) (G : Board K H Y g.d)
    (t : Tape A M Y g.d) (i x q : Nat) (past : In p V) (ahead : Out p M V)
    (post : Option Nat) (msg : HName p) : Prop where
  valid : F.highOK S t i
  next : (F.line t).next i=x
  desk : (F.steady S G t i).command=pair past ahead
  route : msg.applies (F.line t) s.δ x q
  goal : Dossier.OnTarget post msg.goal
  rank : ∃ b, F.hRank S G t i x=some b ∧ ahead.1.options b=msg
  pays : ∀ m, T.plus (T.act past.2 (T.mul (total F t i) m)) ((F.steady S G t i).amount m)
    =ahead.1.y

theorem authorize (donor : Recipient F t j q ahead post slack)
    (pay : HighPair.Direct F S G₂ t i j slack (pair past ahead))
    (next : (F.line t).next i=x₀)
    (seen : (F.line t).Visible s.δ ((F.line t).pick (gate s ahead j)) x₀) :
    Authorized F S G₂ t i x₀ q past ahead post (optionAt F t ahead j x₀) := by
  have e : F.firstAt S G₂ t i=(F.line t).pick (gate s ahead j) := pay.pick donor.clear
  have step : F.okHigh S G₂ t i := ⟨pay.active,by rw [e,next];exact seen.after⟩
  obtain ⟨_,eq,_,hit⟩ := pay.paid
  have reply := donor.every x₀ seen
  refine ⟨pay.active,next,eq,reply.1,reply.2,?_,hit⟩
  refine ⟨key p (F.line t) s.δ ((F.line t).pick (gate s ahead j)) x₀,?_,rfl⟩
  apply rank_valid.mpr
  refine ⟨step,?_,?_⟩
  · rw [e];exact seen
  rw [e];exact (key_value donor.ranks (F.actual t pay.active.1).metric seen).symm

end
end GSH.Settling
