module

public import GSH.Settling.Names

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

def gate (s : GSH.Sites.Scale) (ahead : Out p M V) (j : Nat) :=
  GSH.Sites.front s j (Dispatch.bit s ahead.2)

def optionAt (F : Almanac T R s C L Y) (t : Tape A M Y g.d)
    (ahead : Out p M V) (j x : Nat) :=
  ahead.1.options (key p (F.line t) s.δ ((F.line t).pick (gate s ahead j)) x)

structure Recipient (F : Almanac T R s C L Y) (t : Tape A M Y g.d)
    (j q : Nat) (ahead : Out p M V) (post : Option Nat) (slack : Nat) : Prop where
  ranks : Ranks p s.δ s.g
  later : j≤q
  clear : (F.line t).Clear (gate s ahead j) slack
  every : ∀ x, (F.line t).Visible s.δ ((F.line t).pick (gate s ahead j)) x →
    (optionAt F t ahead j x).applies (F.line t) s.δ x q ∧
    Dossier.OnTarget post (optionAt F t ahead j x).goal

theorem from_plan (A₀ : Timeline T R s C L Y) (text : A₀.line=F.line t)
    {route : Path (F.line t)} (screen : Dispatch.Placed A₀ p i slack target span₀ turn)
    (placed : span₀ j) (sent : J₀.For anchors route s.δ z q target post turn input output action)
    (next : j≤route.time q) :
    Recipient F t j (route.time q) (Dispatch.last J₀.call) (post.map route.time) slack := by
  have f : gate s (Dispatch.last J₀.call) j=GSH.Sites.front s j (Dispatch.bit s turn) := by
    unfold gate Dispatch.last;dsimp;rw [sent.angle]
  have e : (F.line t).pick (gate s (Dispatch.last J₀.call) j)=target := by
    rw [f,←text];exact screen.places.offer _ placed
  refine ⟨screen.ranks,next,?_,?_⟩
  · rw [f,←text];exact screen.places.clear _ placed
  intro x a
  unfold optionAt
  rw [e] at a ⊢
  exact ⟨(sent.names x a).1,Dossier.direct_on (sent.names x a)⟩

end
end GSH.Settling
