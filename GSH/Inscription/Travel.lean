module

public import GSH.Inscription.Armed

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

open Rightward HighPair GSH.Sites
variable {w' w'' rawTail rawPad : Word A} {o' o'' : Run A → Prior → Record D M V b Aux}
   {u' u'' : Program A M V D b Aux g.d} {θ : Nat} {raw : Trial.Cut A}
   {l r' : Nat} {p' : WellFormed L u'}


namespace Stamped
variable (h : Stamped F₀ B C₁ table₀ ν W w o₀ t₀ window origin i a name assign h₀)
include h

theorem leaves (eq : W.coord w a=j) :
    ∃ x e, S.B.west h₀ x ∧ (j:Int)=i+x+e*B.step := by
  subst j
  rcases h.valid with ⟨_,y,fixed⟩|⟨_,_,_,_,_,β,y,e,_,_,_,_,_,live⟩
  · exact ⟨_,0,⟨fixed.bid.fixed.flat.left,_,fixed.dest.seen.1⟩,by simp;omega⟩
  obtain ⟨_,_,_,bid⟩ := live.far
  have := live.move.source.actual.cut
  exact ⟨β,e,(visible bid).1,by omega⟩

theorem motion (size : Stage F₀ B W) (seat : Seated W F₀ B)
    (sp : Bidding.Spliced F₀ seat.pins w w' o' t₀ u' i a b' θ) (flight : Geom.Flight seat.pins w s origin a)
    (slot : Fin l₀) :
    MarkMotion s seat.pins w' a b' i S.F.N.toNat (Periods.onset S) B.step := by
  have eq := sp.west.coord
  rcases h.valid with ⟨_,_,fixed⟩|⟨x,ρ,f,r,G,β,y,e,_,_,_,_,short,live⟩
  · have := (S.F.left fixed.bid.fixed.flat.left).2.1
    exact .inl (by omega)
  obtain ⟨G',stem,shifted,_⟩ := live.land.spliced seat live.lane flight (live.hit slot) sp.west
  have := size.width
  have := Periods.limits S
  have := F₀.space.facts
  have := size.step
  have := size.wide
  apply MarkMotion.shifted live.lane.small (by omega) (by omega) _ shifted
  · rw [stem.start]
    have := live.land.start
    have := live.lane.position flight
    unfold Periods.onset
    unfold Circuit.threshold at short
    omega
  have := live.move.source.actual.cut
  have := live.move.source.forward
  have := live.move.source.nominal.1
  have a₁ := Int.mul_le_mul_of_nonneg_right (show 1≤e by omega) (show 0≤B.step by omega)
  rw [Int.one_mul] at a₁
  omega

end Stamped
end
end GSH.Delivery
