module

public import GSH.Settling.Ruling

@[expose] public section

/-! A reset is valid from the payer's boundary. It may traverse
arbitrarily many intervening letter and bookkeeping symbols. -/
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
open Mixed.Hot Mixed.Cold.Journal Mixed.Cold.Dossier
variable {J₁ : Dispatching F₀} {E₁ : Ledger F₀}
    {σ τ : RegisterState A M V D b Aux g.d}
    {log log₁ : Journal A M (Record D M V b Aux) g.d}
    {v₀ v₁ v₂ : Program A M V D b Aux g.d} {l₁ ℓ ℓ' : Nat}
    {ob : Ticket p M V} {bid : Bid p M V}

theorem Authorized.settle (ok : Authorized F₀ J₁.S J₁.B (erase (σ.script (v₀++v₁))) i x₀ q' past ahead post msg)
    (op : Operating J₁ E₁) (cp : Checkpoint J₁ E₁ log q τ log₁ v₂ post ahead.1.action)
    (cut₀ : Arriving F₀ log q σ (v₀++v₁) r ℓ ℓ')
    (fromHere : Arrived J₁ E₁ σ (v₀++v₁))
    (left : FirstGap (v₀++v₁) v₀.length) (first : σ.position (v₀++v₁) v₀.length=i)
    (last : σ.position (v₀++v₁) r=q') (la : x₀<q')
    (visit : Attend (F₀.changed (σ.script (v₀++v₁))) i)
    (past_ok : Archive.allows E₁ σ.start.past (σ.script (v₀++v₁)) σ.first i (E₁.announce (σ.script (v₀++v₁)) i))
    (openAt : σ.Pending J₁ E₁ (v₀++v₁) (v₀.length+1))
    (dates : Dates E₁ (σ.script (v₀++v₁)) i q')
    (cmp : Comparisons E₁ (σ.script (v₀++v₁)) i q' (Mandate.high ahead.1.action msg.goal)) :
    σ.resume J₁ E₁ v₀ v₁ past.2=τ.resume J₁ E₁ v₂ (rest log q) ahead.1.y := by
  have earlier : headAt σ.past≤i := first ▸ (bounds σ.past _ _).1
  have to_x : headAt σ.past≤x₀ := Nat.le_trans earlier (Nat.le_of_lt ok.later)
  have upper : x₀≤headAt (σ.script (v₀++v₁)) := by
    have v : σ.position (v₀++v₁) r≤headAt (σ.script (v₀++v₁)) :=
      (bounds σ.past _ _).2
    omega
  obtain ⟨start,thenAt⟩ := receives (w:=σ.past) (t:=v₀++v₁) to_x upper
  have funds := (cp.receive op cut₀ ok.goal).1
  have paid := ok.due op.typed visit la past_ok left first start thenAt cut₀.cut last
    dates cmp openAt funds
  exact ok.finish op cp cut₀ fromHere left first start thenAt la last paid

end
end GSH.Settling
