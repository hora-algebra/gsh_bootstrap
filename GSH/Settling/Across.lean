module

public import GSH.Settling.Address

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

namespace Recipient
variable (r₀ : Recipient F t j q ahead post slack)
include r₀

theorem clear_on (h : Boundary.Suffix F t u j j') (small : slack≤s.R) :
    (F.line u).Clear (gate s ahead j') slack := by
  intro x live mark
  have a := r₀.clear
  unfold gate GSH.Sites.front at *
  by_cases l : j'+s.δ+200*s.R≤x
  · have sx := h.shield.site (i:=x-j') (by omega)
    have tr : (F.line t).site (j+(x-j')) := by
      change (F.line t).site (j+(x-j'))=(F.line u).site (j'+(x-j')) at sx
      rwa [sx,show j'+(x-j')=x by omega]
    have eq : (F.line t).bound+j'=(F.line u).bound+j := h.shield.stop
    have := a _ (by omega) tr
    omega
  have := F.space.facts
  omega

theorem again (h : Boundary.Suffix F t u j j') (small : slack≤s.R)
    (eq : q+j'=q'+j) : Recipient F u j' q' ahead post slack := by
  have := r₀.later
  refine ⟨r₀.ranks,by omega,r₀.clear_on h small,?_⟩
  intro x mark
  have e : j'≤x := by
    have bound : min (gate s ahead j') (F.line u).bound ≤
        (F.line u).pick (gate s ahead j') := (search _ _ _).lower
    have := mark.after
    have := mark.live
    unfold gate GSH.Sites.front at *
    omega
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le e
  obtain ⟨n,z⟩ := Nat.exists_eq_add_of_le r₀.later
  obtain ⟨prior,slots,_⟩ := move_name h.symm (Dispatch.bit s ahead.2) mark
  obtain ⟨_,_,send⟩ := move_name h (Dispatch.bit s ahead.2) prior
  have same : optionAt F u ahead j' (j'+m)=optionAt F t ahead j (j+m) := by
    unfold optionAt gate key
    rw [slots]
  obtain ⟨⟨fresh,req⟩,on⟩ := r₀.every _ prior
  rw [same]
  refine ⟨⟨fresh,?_⟩,on⟩
  rw [show q'=j'+n by omega]
  rw [z] at req
  exact send _ _ req

end Recipient
end
end GSH.Settling
