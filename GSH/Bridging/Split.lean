module

public import GSH.Bridging.Filed

@[expose] public section

/-! Equality of the split flag, including a central closing port.
The raw projected offset is recovered from the common lower tag only
in the active case. The common upper tag alone need not carry this age. -/
set_option autoImplicit false
namespace GSH.Bridging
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


open GSH.Fixture
variable {e₁ : Fixture.Line C₀ lamp₀} {k₁ : Fixture.First e₁} {r₁ : Fixture.Level k₁}
    {N₁ : r₁.System Z c₀} {defs : Fixture.Defaults D M V}
variable {b₀ : Nat}

open Boundary Meetings
variable {Z₀ : Panel W w T t₀} {Z₁ : Panel W w' T u'}
    {d₀ : PortRef A M V D b Aux g.d} {a₁ : A}


variable {val val' : Questions b}
theorem split (out : Meetings.Match F₀ (r₁.circuit N₁) r₁.wiring P₀ w w' o₀ o' t₀ u'
      a a' b₀ b' i i' j j' h₀ y table₀ ν)
    (cfg : Scheme F₀ (r₁.circuit N₁) W slack)
    (tagged : PanelRead N₁ W defs o₀) (other : PanelRead N₁ W defs o')
    (left : Filed W P₀ T w o₀ t₀ L i a b₀ val)
    (right : Filed W P₀ T w' o' u' L i' a' b' val')
    (paid : Boundary.Key W w' a' ∨ r₁.plan.plain h₀=true ∨ val=val') :
    NoSplit L t₀ i ↔ NoSplit L u' i' := by
  obtain ⟨_,_,high⟩ := out.donor.present
  obtain ⟨_,_,high'⟩ := out.splice.present
  rcases out.kin with ⟨k,k'⟩|⟨ρ,σ,r,r',q,f,f',c,c',β,β',e,e',α,α',ℓ₀,ℓ₁,a₂,a₃,a₄,
      v₀,v₁,v₂,U,U',pad₀,pad₁,one,two,d₀,d₂,safe,safe'⟩
  · exact iff_of_true (high.whole (high.key_clear k)) (high'.whole (high'.key_clear k'))
  have agree : N₁.plain v₂.tag=false → v₀.tag=v₂.tag ∧ v₁.tag=v₂.tag := by
    intro no
    rw [d₀.request] at no
    exact ⟨safe.resolve_left (by simp [no]),safe'.resolve_left (by simp [no])⟩
  obtain ⟨k₀,_⟩ := cfg.ctrl.compatible (U:=U) (U':=U') d₀.joins d₂.joins
      d₀.shifted.1 d₂.shifted.1 d₀.shifted.2 agree
  have kind : U.frame.kind=U'.frame.kind := U.bits.1.trans (k₀.trans U'.bits.1.symm)
  by_cases silent : U.frame.kind=.passive
  · exact iff_of_true (high.whole (HighOrigin.clear_of one.over silent))
      (high'.whole (HighOrigin.clear_of two.over (kind.symm.trans silent)))
  have on : U'.frame.kind≠.passive := by rwa [←kind]
  have live := high.appears one.over silent
  have next := high'.appears two.over on
  have no : N₁.plain v₂.tag=false := Bool.eq_false_iff.mpr fun yes =>
    silent (U.bits.1.trans (cfg.ctrl.passive (U:=U)
      (d₀.joins.plain d₀.shifted.1 d₀.shifted.2 yes)))
  obtain ⟨l,m⟩ := agree no
  have core := tagged.coherent other one.over.actual two.over.actual
    (d₀.joins.pair l) d₀.joins.equation (d₂.joins.pair m) d₂.joins.equation
    (edgeOf out.twin.slide live next).period
  have ages : U.ref.saved.x=U'.ref.saved.x := by
    have e := congrArg Record.x core
    exact e
  have same : val=val' := by
    rcases paid with k|v|v
    · exact (high'.key_clear k U' two.over.actual next).elim
    · rw [d₀.request,v] at no
      contradiction
    exact v
  rw [left U one.over silent,right U' two.over on,kind,same,ages]


end
end GSH.Bridging
