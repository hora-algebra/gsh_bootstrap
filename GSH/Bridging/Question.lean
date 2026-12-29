module

public import GSH.Meetings.Roles
public import GSH.Mixed.Geom.WestSame
public import GSH.Mixed.Geom.SmoothSpot

@[expose] public section

/-! At a high site a split pair must terminate at the very first subsequent
active declaration. All data for the earlier member are on the original
left. For the second member we need only its entrance and the possible age. -/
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


abbrev Questions (b : Nat) := Option (Gap b) → Prop

theorem listed (b : Nat) : Listed (Questions b) :=
  (Gap.listed b).opt.arrows props False

def mayJoin (L : Nat) (t : Program A M V D b Aux d) (i v : Nat)
    (trim : Fin (3*d+1)) : Questions b :=
  fun ξ => ∃ a : PortRef A M V D b Aux d, a.Known L t ∧ a.output<i ∧
    a.output≤v ∧ a.kind.left ∧ a.kind.right=false ∧
    ∃ y x z, Incidence.near a.saved.y (3*d) y ∧ Incidence.near ξ (3*d) x ∧
      a.output≤z ∧ v≤z ∧ z+y=a.output+a.data.val.endTrim.val ∧ z+trim.val=v+x

theorem applies (old : FirstRole L u' i d₀)
    (large : 3*g.d<L) (past : Smooth a₁ t₀ u' i) :
    NoSplit L u' i ↔
    ¬(d₀.kind.left=false ∧ d₀.kind.right ∧
      mayJoin L t₀ i d₀.input d₀.data.val.startTrim d₀.saved.x) := by
  constructor
  · rintro yes ⟨l,r,a,known,early,next,k,m,why⟩
    have prior := known.from_smooth past early
    exact Nat.not_le_of_gt early
      (yes a d₀ ⟨prior,old.known,next,k,m,l,r,why⟩ (Nat.le_of_lt old.later))
  intro no a c mate late
  apply Nat.le_of_not_gt
  intro early
  have eq : c=d₀ := mate.2.1.same old.known (by omega)
    (Nat.le_antisymm (mate.first large old.known (by have := old.later;omega))
      (old.first c mate.2.1 late))
  subst c
  have known := mate.1.from_smooth past.symm early
  obtain ⟨k,m,l,r,why⟩ := mate.2.2.2
  exact no ⟨l,r,a,known,early,mate.2.2.1,k,m,why⟩

end
end GSH.Bridging
