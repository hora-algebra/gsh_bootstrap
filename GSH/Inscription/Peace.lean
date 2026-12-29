module

public import GSH.Inscription.Allocation
public import GSH.Mixed.Geom.StripBounds
public import GSH.Mixed.Geom.MemoryHigh
public import GSH.Mixed.Geom.RememberHigh
public import GSH.Rightward.Reading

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


theorem stripped (sp : Bidding.Spliced F₀ seat.pins w w' o' t₀ u' i a b' θ) :
    (∀ r, ¬Strip.Present F₀ u' i S.F.N.toNat (Periods.onset S) r B.step) ∨
      ∃ r, Strip.Present F₀ u' i S.F.N.toNat (Periods.onset S) r B.step ∧
        r≤W.coord w' b' ∧ W.coord w' b'≤r+seamMargin W := by
  have := seat.fits.width
  have := Periods.limits S
  have := F₀.space.facts
  exact sp.assessed.high.strip sp.west.strict sp.east rfl (by omega) (by omega) F₀ B.step

theorem peaceful (sp : Bidding.Spliced F₀ seat.pins w w' o' t₀ u' i a b' θ)
    (script : Startup.Script B u' table₀ W o' w')
    (marks : ∀ r, r≤W.coord w' b' → W.coord w' b'≤r+seamMargin W →
      (observed T R u' r).2=none) :
    Encounter F₀ B table₀ ν seat.pins w' o' a b' i (W.coord w' b') u' := by
  have old := sp.assessed
  have lit := old.high.high.light old.high.before sp.east old.high.text
  have pure := Assimilation.plain old.valid old.high old.site seat.fits.width sp.west.strict marks
  refine ⟨⟨script,?_,lit,rfl⟩,pure,_,_,old.high⟩
  have large := old.high.arrival_size
  change W.coord w' b'≤headAt u' at large
  have := old.high.endAt
  have := seat.fits.width
  have := F₀.space.facts
  have hi : i+S.F.N.toNat≤headAt u' := by
    have z := Nat.le_trans old.site.above old.site.visible.after
    unfold GSH.Sites.front at z
    have := F₀.inside old.valid old.site.visible.live
    omega
  rw [desk_mark]
  unfold focus Startup.scan
  apply Strip.missing (by unfold radius;omega) hi
  rcases stripped (seat:=seat) sp with no|⟨r,present,lo,h⟩
  · exact no
  have m := marks r lo h
  rcases present with ⟨_,_,_,v⟩|⟨_,_,_,_,v⟩
  · exact (v.1 m).elim
  exact (v.mark m).elim

end
end GSH.Delivery
