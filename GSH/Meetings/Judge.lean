module

public import GSH.Meetings.Verdict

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


theorem judge {val val' : Z}
    (written : ∀ t u v, assign t u v=val')
    (cfg : Scheme F₀ B W slack) (gauge : Gauge B W ν)
    (h : Stamped F₀ B C₁ table₀ ν W w o₀ t₀ window origin i a name assign h₀)
    (sp : Bidding.Spliced F₀ seat.pins w w' o' t₀ u' i a b' θ)
    (script : Startup.Script B u' table₀ W o' w')
    (flight : Geom.Flight seat.pins w s origin a)
    (slot : Fin l₀)
    (exA : Encounter F₀ B table₀ ν seat.pins w'' o'' a' a' i' j' u'')
    (bill : ReceiptAs F₀ B C₁ table₀ ν seat.pins w'' o'' a' a' i' j' u'' h₁ y val)
    (past : TwinSuffix T W w'' w' a' b' o'' o' u'' u') :
    HighPair.Direct F₀ S (desk F₀ B table₀ ν) u' i (W.coord w' b') slack
      (pair (S.west h₀) (S.east h₁)) ∨
    (h₀=h₁ ∧ Match F₀ B C₁ seat.pins w'' w' o'' o' u'' u' a' a a' b' i' i j' (W.coord w' b') h₁ y table₀ ν ∧
      (Boundary.Key W w' a ∨ π.plain h₁=true ∨ val=val')) := by
  rcases stripped (seat:=seat) sp with absent | ⟨r,present,lo,hi⟩
  · have marks := sp.assessed.high.no_mark sp.west.strict sp.assessed.far
      (h.motion cfg.size seat sp flight slot) absent
    have exB := peaceful (ν:=ν) (seat:=seat) sp script marks
    have arm := h.arms val' written seat cfg.size sp.west flight exB.pure slot
    rcases decidePair cfg exA exB past bill arm with win|⟨same,ret,kin,label⟩
    · exact .inl win
    have f := Nat.le_trans sp.assessed.site.above sp.assessed.site.visible.after
    unfold GSH.Sites.front at f
    exact .inr ⟨same,⟨exA,exB,past,bill.erase,by omega,ret,kin⟩,label⟩
  left
  have live : W.coord w'' a'≤F₀.stop u'' := by
    rw [exA.env.seam]
    exact Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) exA.pure.stop)
      (Nat.le_of_lt exA.pure.active.2.2.2.1)
  obtain ⟨_,_,orig⟩ := exA.present
  have suff := Boundary.from_twin cfg.atLast cfg.fin exA.pure.active.1 sp.assessed.valid
    orig.fit live past
  rw [exA.env.seam] at suff
  have seen := Rejoin.receiver suff cfg.size.delay bill.dest.seen
  have ok := (Assimilation.approach sp.assessed.valid sp.assessed.high sp.assessed.site
    seat.fits.width).active
  have test := contact cfg.size gauge (h.leaves sp.west.coord) seen lo hi
  exact signal cfg.size ok test present table₀ lo (by
    have := gauge.cover;have := gauge.room;have := cfg.side;omega)

end
end GSH.Meetings
