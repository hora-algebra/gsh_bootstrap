module

public import GSH.Bridging.Enabled
public import GSH.Inscription.Buried

@[expose] public section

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


open Bidding CountClock
variable {val val' : Z} {Z₂ : Panel W w'' T u''} {i₁ i₂ : Nat}
    {src dst first : N₁.Arm} {δ₁ δ₂ : Int} {p'' : WellFormed L u''}

theorem across (cfg : Scheme F₀ (r₁.circuit N₁) W slack)
    (tagged : PanelRead N₁ W defs o'') (other : PanelRead N₁ W defs o')
    (clk : Dispatch.Clock D lamp₀)
    (old : HighOrigin P₀ w'' o'' (F₀.actual u'' p'') i₁ a' a' i₂ i')
    (new : HighOrigin P₀ w' o' (F₀.actual u' p') (a-Trial.reach g) a b' (b'+Trial.reach g) i)
    (past : TwinSuffix T W w'' w' a' b' o'' o' u'' u')
    (over : Occupies P₀ o'' Z₂ a' a')
    (act : Z₁.Actual o') (hit : Crossing P₀ Z₁ a b')
    (one : N₁.Contact (Z₂.run.count R) δ₁ (.long first) (.long dst))
    (two : N₁.Contact (Z₁.run.count R) δ₂ (.long src) (.long dst))
    (eq : first.tag=dst.tag) (same : src.tag=dst.tag) :
    Crossing P₀ Z₂ a' a' ∧
    RoleMiddle L u'' u' (W.coord w'' a') (W.coord w' b') i' i Z₂.ref Z₁.ref := by
  have before := one.pair eq
  have after := two.pair same
  have both := before.agrees one.equation after two.equation
  have kind : Z₂.frame.kind=Z₁.frame.kind := by
    rw [Z₂.bits.1,Z₁.bits.1,cfg.ctrl.kind,cfg.ctrl.kind]
    exact both.2.1
  have earlier := old.appears over (fun e => hit.central.active (Z₁.bits.1.symm.trans
    (kind.symm.trans e)))
  have core := tagged.coherent other over.actual act before one.equation after two.equation
    (edgeOf past.slide earlier hit).period
  have turn : a₀.total∣(g.period:Int) := by
    rw [tagged.raw.period]
    exact Int.dvd_trans (r₁.turn clk) N₁.s.controls
  exact ⟨earlier,old.first_middle new past over.actual earlier act hit kind
    (by rw [cfg.ctrl.trim,cfg.ctrl.trim];exact both.2.2.1)
    core turn (Mix.Residues.down both.2.2.2.1 (r₁.turn clk))⟩



end
end GSH.Bridging
