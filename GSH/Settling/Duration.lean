module

public import GSH.Settling.Span

@[expose] public section

/-! A high request enters its orbit on the very next visit. A general
address stops at its orbit reference before the final bounded search. -/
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
namespace Authorized
variable (ok : Authorized F₀ J₁.S J₁.B (erase (σ.script t₀)) i x₀ q past ahead post msg)
include ok

theorem duration (visit : Attend (F₀.changed (σ.script t₀)) i) (late : σ.first≤i) :
    let P₁ := F₀.changed (σ.script t₀)
    block P₁ i+1+msg.count.val≤block P₁ q ∧
      block P₁ q≤block P₁ i+1+msg.count.val+400 := by
  let P₁ := F₀.changed (σ.script t₀)
  have b := ok.attend visit late
  have e : P₁.chart.step i 1=x₀ :=
    (Journal.next _ σ.past t₀ late).trans ok.next
  obtain ⟨_,n,early⟩ := visit
  have start : block P₁ x₀=block P₁ i+1 := P₁.proceed early e b.1
  have low : headAt σ.past≤x₀ := Nat.le_trans late (Nat.le_of_lt ok.later)
  have goal : msg.goal.points P₁ s.δ x₀ False q := (current_goal (t:=t₀) low _).mpr ok.route.2
  rw [HName.goal] at goal
  have intro₀ := b
  obtain ⟨_,z,mid⟩ := b
  change block P₁ i+1+msg.count.val≤block P₁ q ∧ _
  change _ ∧ block P₁ q≤block P₁ i+1+msg.count.val+400
  rw [←start]
  split at goal
  · have target : block P₁ q=block P₁ x₀+msg.count.val := P₁.proceed mid goal.2.2 goal.1
    omega
  let a := P₁.chart.step x₀ msg.count.val
  have ref : Orbit P₁ x₀ a := ⟨goal.2.reference_live,_,rfl⟩
  have atA : Attend P₁ a := Orbit.add intro₀ ref
  have atQ : block P₁ a=block P₁ x₀+msg.count.val := P₁.proceed mid rfl ref.1
  have before : a≤q := Nat.le_of_lt goal.2.before
  have later : block P₁ a≤block P₁ q := P₁.label_mono before
  have charge : (F₀.line (erase (σ.script t₀))).clock s.δ q≤
      (F₀.line (erase (σ.script t₀))).clock s.δ a+2000*s.δ := by
    rw [←Journal.cost _ (σ.script t₀),←Journal.cost _ (σ.script t₀) _ a]
    exact goal.2.maxCost
  have stop : block P₁ q≤block P₁ a+400 :=
    delay_cost (t:=t₀) (F₀.measured _ ok.valid.1) before
      (Nat.le_trans low ref.le) atA goal.2.alive charge
  omega

theorem timely (visit : Attend (F₀.changed (σ.script t₀)) i) (late : σ.first≤i)
    (mature : 2*E₁.times.mature≤p.L.H)
    (wait : 2*(E₁.times.near+E₁.times.delay)≤p.L.H) (long : 1≤p.L.H) :
    Dates E₁ (σ.script t₀) i q := by
  obtain ⟨lo,hi⟩ := ok.duration visit late
  have c := ok.route.1
  unfold HName.fresh at c
  have h : msg.count.val<30*p.L.H+1 := msg.count.isLt
  exact ⟨by unfold capacity;omega,by omega,by omega⟩

end Authorized

end
end GSH.Settling
