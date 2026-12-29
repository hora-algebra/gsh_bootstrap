module

public import GSH.Settling.Weak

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
open Mixed.Hot Mixed.Cold.Journal Mixed.Cold.Dossier
variable {J₁ : Dispatching F₀} {E₁ : Ledger F₀}
    {σ τ : RegisterState A M V D b Aux g.d}
    {log log₁ : Journal A M (Record D M V b Aux) g.d}
    {v₀ v₁ v₂ : Program A M V D b Aux g.d} {l₁ ℓ ℓ' : Nat}
    {ob : Ticket p M V} {bid : Bid p M V}

namespace Confirmed
variable (h : Confirmed J₁ E₁ σ t₀ k r bid)
include h

theorem sign (test : Comparisons E₁ (σ.script t₀) (σ.position t₀ k) (σ.position t₀ r) bid.plan) (on : ((σ.sample J₁ E₁ t₀).notice (l+1)).present)
    (early : k<l) (late : l<r)
    (exposed : ¬(σ.sample J₁ E₁ t₀).Hidden E₁.times (k+1) (l+1))
    (held : ¬(σ.sample J₁ E₁ t₀).exempt (k+1) (l+1)) :
    (σ.sample J₁ E₁ t₀).sign a₀ (k+1) (l+1) := by
  have gap := Archive.heard on
  have low : σ.position t₀ k<σ.position t₀ l := point_strict _ gap early
  have high : σ.position t₀ l<σ.position t₀ r := point_strict _ h.right late
  rw [Booklet.sign,h.notice,Archive.query gap]
  by_cases slot : (E₁.announce (σ.script t₀) (σ.position t₀ l)).isSlot
  · have index : (σ.sample J₁ E₁ t₀).kind (l+1)=.slot := by rw [Booklet.slot,Archive.query gap];exact slot
    have clear := fun x => exposed ⟨.inl ⟨h.kind,index⟩,x⟩
    have y := Nat.lt_of_not_ge clear
    rw [h.notice] at y
    change (σ.sample J₁ E₁ t₀).clock (k+1)+E₁.times.near<(σ.sample J₁ E₁ t₀).clock (l+1) at y
    rw [Archive.time h.valid,Archive.time h.valid] at y
    obtain ⟨_,_,old⟩ := E₁.slot.mp slot
    obtain ⟨a,c,own,at₀,_⟩ := PortRef.Owned.spots old
    rw [←at₀,(E₁.low_at h.valid own).1]
    have row : RowsAt a₀ 0 (E₁.voice.row (erase (σ.script t₀)) (σ.position t₀ k))
        (E₁.voice.row (erase (σ.script t₀)) (σ.position t₀ k)) := rfl
    apply (same_signed row a.norm_ok.column).mp
    exact test.low a own.start (by rwa [at₀]) (by rwa [at₀]) (by rwa [at₀])
  have visit : (σ.sample J₁ E₁ t₀).kind (l+1)=.visit := by
    rw [Booklet.visit,Archive.query gap]
    exact ⟨Nat.succ_ne_zero _,slot⟩
  rw [Archive.query gap] at on
  have v := ((E₁.visit slot).mp on).2
  rw [E₁.high_at h.valid v]
  apply test.high _ v low high
  rw [Booklet.exempt,h.say] at held
  intro bad
  apply held
  refine ⟨visit,.inr ⟨bad.1,?_⟩⟩
  change (σ.sample J₁ E₁ t₀).clock (r+1)=(σ.sample J₁ E₁ t₀).clock (l+1)
  rw [Archive.time h.valid,Archive.time h.valid]
  exact bad.2

end Confirmed
end
end GSH.Settling
