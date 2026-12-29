module

public import GSH.Mixed.Geom.MatchedLinks

@[expose] public section

set_option autoImplicit false
namespace GSH.Meetings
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



open GSH.Relocation

variable {v₀ v₁ : Program A M V D b Aux g.d} {j₁ j₂ m n' m' q' : Nat}


set_option maxHeartbeats 2100000 in
theorem Match.restartHH (out : Match F₀ (r₁.circuit N₁) r₁.wiring P₀ w w' o₀ o' t₀ u'
      a a' b₀ b' i i' j j' h₀ y table₀ ν)
    (cfg : Scheme F₀ (r₁.circuit N₁) W slack)
    (tagged : PanelRead N₁ W defs o₀) (other : PanelRead N₁ W defs o')
    (clk : Dispatch.Clock D lamp₀)
    (d : NextLink F₀ t₀ v₀ n m i q j j₁ k) (d' : NextLink F₀ u' v₁ n' m' i' q' j' j₂ k)
    (base : Chapter L t₀ v₀ n m i) (base' : Chapter L u' v₁ n' m' i')
    (phase : EqAt a₀ ((j':Int)-j) i i') (aligned : NoSplit L t₀ i ↔ NoSplit L u' i')
    (joint : Late F₀ v₀ v₁ (j₁+k) (j₂+k))
    (anchor : F₀.okHigh S (desk F₀ (r₁.circuit N₁) table₀ ν) t₀ i →
      j+s.δ+200*s.R≤F₀.firstAt S (desk F₀ (r₁.circuit N₁) table₀ ν) t₀ i) :
    MatchedLinks F₀ S (desk F₀ (r₁.circuit N₁) table₀ ν) v₀ v₁ q q' j₁ j₂ k := by
  have l := d.retains cfg.size.toFits cfg.laws table₀ ν
  have r := d'.retains cfg.size.toFits cfg.laws table₀ ν
  have adj := d.adjust;have adj' := d'.adjust
  have main := through_links l r adj adj' out.main
  have room : j₁+s.δ+200*s.R≤(F₀.line v₀).next q := by
    have := out.distant;have := l.time;omega
  have room' : j₂+s.δ+200*s.R≤(F₀.line v₁).next q' := by
    have := out.room;have := r.time;omega
  have pa := out.paired cfg tagged other clk
  obtain ⟨close,seals⟩ := pa.boundary d d' base base' cfg.atLast out.donor.pure.start
    out.splice.pure.start (by omega) (by omega) joint (out.close cfg).toSuffix
  refine ⟨close,d.awake,d'.awake,seals,
    d.nosplit.symm.trans (aligned.trans d'.nosplit),?_,main,room,?_,joint,
    chargeStep d.new d.awake.1 (by omega) d.expense,
    chargeStep d'.new d'.awake.1 (by omega) d'.expense,?_⟩
  · exact placed phase (by have := d.eq;omega) (by have := d'.eq;omega) adj adj'
  · intro h
    have := anchor (l.both.mpr h);have := l.first;omega
  intro x y late late' eq site site' near near'
  have := (F₀.line v₀).next_adv q;have := (F₀.line v₁).next_adv q'
  obtain ⟨u,_,a,p⟩ := d.extendsAt cfg.size.toFits cfg.laws
    (show q≤x by omega) site near table₀ ν
  obtain ⟨v,_,b,r⟩ := d'.extendsAt cfg.size.toFits cfg.laws
    (show q'≤y by omega) site' near' table₀ ν
  exact through_links p r adj adj' (out.retains cfg (by have := l.time;omega) (by omega))

end
end GSH.Meetings

