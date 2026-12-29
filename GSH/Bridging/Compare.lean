module

public import GSH.Bridging.Direct

@[expose] public section

/-! The complete dichotomy on the two actual high contacts.
In the agreement case the western row is used only to read the split flag. -/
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

variable {encode : Vetting.Page a₀ b → Z} {decode : Z → Vetting.Page a₀ b}
    {ν₀ : Int} {ξ' : X}
open Settling

variable {q' q₁ : Nat} {post' : Option Nat} {F₁ : Seated W F₀ (r₁.circuit N₁)}

set_option maxHeartbeats 1050000 in
theorem compare (r : Booked F₁ r₁.wiring table₀ ν μ₁ encode D₀ costs slack w o₀ t₀
    window origin i a q post anchors ξ h₀)
    (h : Donor F₁ r₁.wiring table₀ ν μ₁ decode costs slack w'' o'' u'' i' a' j' q' post' ξ' h₁)
    (read : ∀ x, decode (encode x)=x)
    (cfg : Scheme F₀ (r₁.circuit N₁) W slack) (gauge : Gauge (r₁.circuit N₁) W ν)
    (small : slack≤s.R) (room : seamSpace s g C)
    (sp : Bidding.Spliced F₀ F₁.pins w w' o' t₀ u' i a b' (Dispatch.bit s (S.east h₀).2))
    (past : TwinSuffix T W w'' w' a' b' o'' o' u'' u')
    (same : WestData W w a o₀ o')
    (script : Startup.Script (r₁.circuit N₁) u' table₀ W o' w')
    (tagged : PanelRead N₁ W defs o'') (other : PanelRead N₁ W defs o')
    (time : q'+W.coord w' b'=q₁+j') :
    (Authorized F₀ S (desk F₀ (r₁.circuit N₁) table₀ ν) u' i ((F₀.line u').next i) q₁
      (S.west h₀) (S.east h₁) post' (optionAt F₀ u' (S.east h₁) (W.coord w' b') ((F₀.line u').next i)) ∧
      F₀.anchor S (desk F₀ (r₁.circuit N₁) table₀ ν) u' i=
        Bidding.arrivalAt F₀ W w' u' b' (Dispatch.bit s (S.east h₁).2)) ∨
    (h₀=h₁ ∧ ξ'=ξ ∧ EqAt a₀ (W.coord w' b'-j':Int) i' i ∧
      (NoSplit L u'' i' ↔ NoSplit L u' i) ∧
      ∃ y, Meetings.Match F₀ (r₁.circuit N₁) r₁.wiring F₁.pins w'' w' o'' o' u'' u' a' a a' b'
      i' i j' (W.coord w' b') h₁ y table₀ ν) := by
  obtain ⟨y,val,bill,first⟩ := h.sent
  let z := Vetting.page F₀ W w o₀ t₀ origin i costs
  rcases Meetings.judge (seat:=F₁) (val':=encode z) (fun _ _ _ => rfl)
    cfg gauge r.stamp sp script r.winner.flight r.slot h.arm bill past with paid|⟨eq,m,known⟩
  · exact .inl (h.direct cfg small room sp past time paid)
  have last : Filed W F₁.pins T w' o' u' L i a b' z.1 := file cfg.size r.stamp F₁ r.winner sp same
  have ink := r.ink
  rw [sp.west.coord] at ink
  obtain ⟨link,atSite⟩ := Delivery.aligned h.ink ink eq.symm
  refine .inr ⟨eq,link,atSite,split m cfg tagged other first.split last ?_,y,m⟩
  exact Or.imp_right (Or.imp_right (fun e => congrArg Prod.fst ((congrArg decode e).trans (read z)))) known


end
end GSH.Bridging
