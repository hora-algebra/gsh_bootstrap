module

public import GSH.Early.Docket

@[expose] public section

set_option autoImplicit false
namespace GSH.Terminal
noncomputable section
open Classical Mixed Mixed.PacketSpec Setup Dispatch Necklaces CountClock Wiring
variable {A M V P R I J H E X Y : Type} {T : Avoider.Action A M V} {p : Param}
    {U : Beacon.Tables p} {n : Nat} {D : Beacon.Ports U n}
    {K : Service T p} {c : Nat}
variable {G : Pinning.Config E K.n K.τ} {S : Station K G}
    {f g : High.Line A} {q v x y z Q d u r δ m ℓ : Int}

variable {C : Equipment S D Q} {π : Plan J H S.tag}
    {L : Orbit.Lamp A} {a₀ : Orbit.Factors L} {clock : Clock D a₀}
    {J₀ : Instructions D M V} {role : Physical.Role K.n}
    {veto : Int → Prop} {Δ : Int → Prop}
variable {h : H} {k b left α Z e num step : Int} {t : S.tag}

variable {C₀ : Equipment S D L.Q}
    {N : CountClock.Machine π I Y c} {j : Pitch π} {R₀ : Pilot.Registry S.tag num S.F.N}
    {C₁ : Harness C₀ π} {s t₀ : Screen} {aux : Y}
    {a₁ w₁ : N.Arm} {k₀ : Nat} {H₀ : Header D M V}

variable {name : Call p M V}
    {φ : Option (Necklaces.Name L.Q A × Stamp L.Q)} {o : Option (Stamp L.Q)}
    {C₂ : Field N j L num x z left ℓ r m}

variable {assign : S.tag → Int → Int → Y} {schedule : S.tag → Int → S.tag → Int}
    {w : Int}

open Mix Mix.Rounding
variable {y₀ p₀ j₀ c₀ v₀ ρ κ w₀ l₀ d₀ : Int}
    {t' : S.tag} {b₀ : Bool} {Y₀ : S.tag → Prop}

variable {h' : H} {i : S.tag} {pad drop tail : Int}

variable {Ys reach : Int}

variable {B : Type} {o₀ : Survey A} {u₀ : Option (Survey A)}

variable {k' v' δ' : Int}


variable {entry : Docket S} {o' : Survey A}

namespace Early
variable (W : Early L C₀)

def guess (δ w u : Int) := W.reach+δ+w-u
structure Listed (o : Survey A) (z : Int)
    (t : S.tag) (u δ w : Int) : Prop where
  live : o.later=true
  large : L.Q<o.q
  size : o.q≤W.d
  ticket : Ticket W.reg W.step W.reach (4*W.d) o.span t u δ
  position : cuts L o W.d w
  phase : ∃ d, C₀.offset t=some d ∧ L.allowed o.q o.phase w d.val
  compare : hitNear S o z (W.guess δ w u)

def heading (o : Survey A) (δ w u : Int) :=
  o.head (W.guess δ w u)/G.D

def menu (o : Survey A) (z : Int) (x : Int) :=
  ∃ t u δ w, W.Listed o z t u δ w ∧ W.heading o δ w u=x

def display (o : Option (Survey A)) (z : Int) (x : Int) :=
  ∃ v, o=some v ∧ W.menu v z x
def survives (o : Survey A) (z : Int) (t : S.tag) (u δ w : Int) :=
  W.Listed o z t u δ w ∧
    Pinning.passes S.B.W.P.A (W.display (some o) z) (z/G.D) (W.heading o δ w u)

def Far (o : Survey A) (z : Int) (t : S.tag) (out : Out p M V) (w : Int) :=
  ∃ u δ t', W.survives o z t u δ w ∧ Right S (o.bare w) t' ∧ S.east t'=out

def jump (o : Survey A) (δ : Int) := o.east (-δ)-o.head W.reach

def probe (o : Survey A) (z δ : Int) (χ₀ : Block S L.Q) :=
  C₀.guard.seen S.B z (W.jump o δ) χ₀

structure Tiny (entry : Docket S) (o : Survey A) (s : Short L.Q o.q o.phase) (t : S.tag)
    (u δ : Int) (mark : Stamp L.Q) (χ₀ : Block S L.Q) : Prop where
  live : o.later=true
  onset : o.extra=true
  size : o.q≤W.d
  ticket : Ticket W.reg W.step W.reach (300*W.Ys) o.span t u δ
  trigger : entry.2 t=true
  name : (own C₀ t).atPhase s.typeOf mark
  opened : C₀.guard.West S.B t u χ₀

structure AtEnd (o : Survey A) (s : Short L.Q o.q o.phase)
    (z u δ : Int) (mark : Stamp L.Q) (w : Int) (i : S.tag) : Prop where
  last : 0≤ -w ∧ -w<o.q
  phase : s.phase w=mark
  compare : hitNear S o z (W.guess δ w u)
  native : (own C₀ i).native s.typeOf
  next : ¬(own C₀ i).atPhase s.typeOf mark
  right : Right S (o.bare w) i

def verdict (o : Survey A) (s : Short L.Q o.q o.phase)
    (z u δ : Int) (mark : Stamp L.Q) (χ₀ : Block S L.Q) (out : Out p M V) :=
  GuardBook.Foreign C₀.board.toScale s.typeOf (W.probe o z δ χ₀) out ∨
    GuardBook.Native C₀.board.toScale s.typeOf mark (W.probe o z δ χ₀) ∧
      ∃ w t, W.AtEnd o s z u δ mark w t ∧ S.east t=out

def NearHit (entry : Docket S) (o : Survey A) (z : Int) (t : S.tag) (out : Out p M V) (y : Int) :=
  ∃ s u δ mark χ₀, W.Tiny entry o s t u δ mark χ₀ ∧
    W.verdict o s z u δ mark χ₀ out ∧ y= -δ

def emitted (entry : Docket S) (o : Survey A) (z : Int) (t : S.tag) (a : Out p M V)
    (v : TPoint W.Ys) :=
  W.Far o z t a (relative v) ∨ W.NearHit entry o z t a (relative v)

def closure (entry : Docket S) (o : Option (Survey A)) (z : Int) (b : S.tag × Out p M V × TPoint W.Ys) :=
  ∃ a, o=some a ∧ W.emitted entry a z b.1 b.2.1 b.2.2

def selected (entry : Docket S) (o : Option (Survey A)) (z : Int) : Option (S.tag × Out p M V × TPoint W.Ys) :=
  if h : ∃ v, W.closure entry o z v then some (Classical.choose h) else none

def terminal (entry : Docket S) (send : TPoint W.Ys → B) (z : Int) (o : Option (Survey A)) :
    Pulse.Extra (Call p M V) V B M K.n :=
  (W.selected entry o z).map fun b => direct S b.1 b.2.1 (some (send b.2.2))


def inquiry (S : Station K G) (B : Type)
    (entry : Docket S) (z : Int) (o : Option (Survey A)) :
    Pulse.Extra (Call p M V) V B M K.n :=
  o.bind fun a =>
    if h : a.informed=true ∧ 0≤z ∧ z≤S.F.N then
      (entry.1 (store z h.2.1 h.2.2)).map fun t =>
        direct S t (S.east t) none
    else none

def calls (entry : Docket S) (send : TPoint W.Ys → B)
    (mark : Option (Pulse.Directed (Call p M V) V B)) (z : Int) (o : Option (Survey A)) :
    Station.Calls p M V B K.n :=
  ⟨mark,inquiry S B entry z o,W.terminal entry send z o⟩

end Early
end
end GSH.Terminal
