module

public import GSH.Bridging.Across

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
variable {val val' : Z} {Z₂ : Panel W w'' T u''}
    {src : N₁.Arm}

set_option maxHeartbeats 1450000 in
theorem collision
    (cfg : Scheme F₀ (r₁.circuit N₁) W slack)
    (tagged : PanelRead N₁ W defs o'') (other : PanelRead N₁ W defs o')
    (clk : Dispatch.Clock D lamp₀)
    (sp : Spliced F₀ F₁.pins w w' o' t₀ u' i a b' θ)
    (past : TwinSuffix T W w'' w' a' b' o'' o' u'' u')
    (ex : Encounter F₀ (r₁.circuit N₁) table₀ ν F₁.pins w'' o'' a' a' i' j' u'')
    (idle : (S.F.info h₁).1≠.positive → Idle N₁ W w'' a')
    (bill : ReceiptAs F₀ (r₁.circuit N₁) r₁.wiring table₀ ν F₁.pins w'' o'' a' a' i' j' u'' h₁ y val)
    (act : Z₁.Actual o') (hit : Crossing F₁.pins Z₁ a b')
    (left : Enabled N₁ (Z₁.run.leftAge R a) h₀ src val') :
    h₀=h₁ ∧ val=val' ∧ ∃ Z₂ : Panel W w'' T u'', Z₂.Actual o'' ∧
      Crossing F₁.pins Z₂ a' a' ∧
      RoleMiddle L u'' u' j' (W.coord w' b') i' i Z₂.ref Z₁.ref := by
  obtain ⟨_,_,old⟩ := ex.present
  rcases bill.bid with ⟨_,base⟩|⟨ρ,r,q,f,c,β,e,α,ℓ₀,a₂,v₀,U,a₄,v₂,key,veto,one,stamp,safe,auth,bid,tagged₀⟩
  · have room : a'+g.G≤w''.length := by
      have := past.slide.extent;have := sp.east.ahead;omega
    have gap := (idle base.fixed.no).move (past.slide.review room) old.after
    exact (idle_excluded cfg.ctrl cfg.sc hit left.valid left.shifted left.age gap).elim
  have age := stamp.age
  have pos := ρ.pos
  rw [show ρ.q.toNat=q by have := one.exact;omega] at age
  obtain ⟨_,deep⟩ := one.positive old.fit cfg.sc cfg.size cfg.grid bill.dest.seen stamp.outlet age
  have far : a'+2*g.d≤U.run.hi := by
    have := one.track.last
    have := one.deep
    have := cfg.size.scale
    have := (r₁.circuit N₁).size
    have := (r₁.circuit N₁).wide
    omega
  have width := rim_age F₁.pins hit past.slide.symm one.over.cross far
  obtain ⟨_,join⟩ := linkWith cfg.sc hit.crosses left.valid left.age
    (right:=.long v₂) stamp.outlet.valid (width.trans (one.right.trans age))
  obtain ⟨eq,marked⟩ := live_pair cfg.ctrl hit join left.shifted deep.shifted.2
  rw [deep.request] at marked
  have m := safe.resolve_left (by simp [marked])
  have stamp₀ : h₀=h₁ := by
    obtain ⟨d,hd,hx⟩ := left.label
    rw [eq,deep.target.name] at hd
    rw [←hx,←deep.target.tag,Sum.inr.inj hd]
  have field : val=val' := by rw [←tagged₀,←left.extras,m,eq]
  have both := across cfg tagged other clk old sp.assessed.high past one.over act hit deep.joins join m eq
  rw [ex.env.seam] at both
  exact ⟨stamp₀,field,U,one.over.actual,both⟩



end
end GSH.Bridging
