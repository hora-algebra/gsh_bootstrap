module

public import GSH.Inscription.Calm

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

variable {angle : a₀.Point} {μ₁ : Inscription.Labels C₀ (X × a₀.Point)}


open CountClock Boundary
variable {Z₁ : Panel W w' T u'} {Z₂ : Panel W w'' T u''}
    {src dst : N.Arm} {pad : Int} {h₁ : S.tag}

theorem linkWith (sc : Counter.Fits N.s g) (over : Straddle Z₁ a b')
    (left : N.Left src) (age : Z₁.run.leftAge R a=src.face.age N.s)
    {right : N.Receiver} (valid : right.valid) (width : Z₁.run.rightAge R b'=right.age) :
    ∃ pad, N.Contact (Z₁.run.count R) pad (.long src) right := by
  obtain ⟨z,k,_⟩ := over.ages
  refine ⟨z,left,valid,?_⟩
  rw [age,width,sc.period] at k
  exact k

theorem idle_excluded (ctrl : Counted W N) (sc : Counter.Fits N.s g)
    (hit : Crossing P₀ Z₁ a b')
    (left : N.Left src) (tag : N.shifted src.tag) (age : Z₁.run.leftAge R a=src.face.age N.s)
    (clear : Idle N W w' b') : False := by
  have lit := hit.central
  have start := lit.exposed.before
  have hi := lit.far
  have bound := lit.exposed.order
  rcases clear with no|⟨G,tgt,run,lo,stop,good,vacant,dist⟩
  · have := no.excludes lit.exposed.trueRun (by omega)
    omega
  rw [←lit.on_right run lo stop] at dist
  obtain ⟨_,pp⟩ := linkWith sc hit.crosses left age good dist.symm
  have eq := pp.reads (fun _ _ e => by rw [vacant] at e;cases e)
  obtain ⟨e,v⟩ := tag
  have missing : tgt.inc=none := by cases tgt <;> first | rfl | cases vacant
  rw [Machine.intended,Machine.Sender.inc,v,missing] at eq
  exact lit.active (ctrl.passive (U:=Z₁) eq)

theorem live_pair (ctrl : Counted W N) (hit : Crossing P₀ Z₁ a b')
    (pp : N.Contact (Z₁.run.count R) pad (.long src) (.long dst))
    (tag : N.shifted src.tag) (second : N.shifted dst.tag) :
    src.tag=dst.tag ∧ N.plain dst.tag=false := by
  have silent : N.table.read (Z₁.run.count R)≠.blank :=
    fun low => hit.central.active (ctrl.passive (U:=Z₁) low)
  refine ⟨?_,Bool.eq_false_iff.mpr fun e => silent (pp.plain tag second e)⟩
  apply Classical.byContradiction
  intro d
  have unequal : Machine.distinct (.long src) (.long dst) :=
    fun _ e₀ e₁ => d (Option.some.inj (e₀.trans e₁.symm))
  obtain ⟨_,t₁⟩ := tag
  obtain ⟨_,t₂⟩ := second
  apply silent
  rw [pp.reads unequal,Machine.intended,Machine.Sender.inc,Machine.Receiver.inc,t₁,t₂]
  rfl

theorem rim_age (pin : Pins W)
    (hit : Crossing pin Z₁ a b') (slide : Slide R w' w'' b' a')
    (cross : Straddle Z₂ a' a') (far : a'+2*g.d≤Z₂.run.hi) :
    Z₁.run.rightAge R b'=Z₂.run.rightAge R a' := by
  have h := hit.central
  obtain ⟨G,rim,good,start⟩ := slide.rim h.exposed.trueRun
    (by have := h.exposed.before;have := h.exposed.order;omega) (by have := h.far;omega)
  have := W.margins
  have := Nat.le_mul_of_pos_right (40*W.C) h.exposed.trueRun.positive
  have := h.far
  have := rim.right
  have eq := good.unique Z₂.ok.run (by have := cross.before;omega)
  subst G
  exact rim.age pin.covariant h.exposed.trueRun (by
    have := h.exposed.trueRun.offset;have := h.exposed.trueRun.small;have := h.exposed.before;have := h.exposed.order;omega) Z₂.ok.run
    (by have := Z₂.ok.run.offset;have := Z₂.ok.run.small;have := cross.before;omega)

end
end GSH.Delivery
