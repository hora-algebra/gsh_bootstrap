module

public import GSH.Terminal.Tiny

@[expose] public section

/-!
A terminal emits the direct pair, a positive selector, and
a signed displacement relative to the first break. Both
kinds of terminal use the same finite type of displacements.
-/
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
variable {y₀ a p₀ j₀ c₀ v₀ ρ κ w₀ l₀ d₀ : Int}
    {t' : S.tag} {b₀ : Bool} {Y₀ : S.tag → Prop}

variable {h' : H} {i : S.tag} {pad drop tail : Int}

variable {Ys reach : Int}

variable {B : Type} {o₀ : Survey A} {u₀ : Option (Survey A)}

variable {k' v' δ' : Int}

namespace Circuit
variable (W : Circuit L C₀ N)
    {b' : Int} {i' : S.tag}

variable {α₀ α₁ : Out p M V} {m₀ m₁ : TPoint W.Ys}

theorem near_unique (a : W.NearHit o₀ z t α₀ w) (b : W.NearHit o₀ z t' α₁ w₀) :
    t=t' ∧ α₀=α₁ ∧ w=w₀ := by
  obtain ⟨s,u,δ,r,d,h,l,rfl⟩ := a
  obtain ⟨s',u',δ',r',d',h',l',rfl⟩ := b
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := W.tiny_unique h h'
  refine ⟨rfl,?_,rfl⟩
  rcases l with e | ⟨e,v,y,k,rfl⟩ <;> rcases l' with f | ⟨f,v',y',k',rfl⟩
  · exact e.unique f
  · exact False.elim (e.exclusive f)
  · exact False.elim (f.exclusive e)
  · rw [(W.end_unique k k').2]

def emitted (o : Survey A) (z : Int) (t : S.tag) (a : Out p M V)
    (v : TPoint W.Ys) :=
  W.Far o z t a (relative v) ∨ W.NearHit o z t a (relative v)

theorem incompatible (a : W.Far o₀ z t α₀ w) (b : W.NearHit o₀ z t' α₁ w₀) : False := by
  obtain ⟨_,_,_,v,_⟩ := a
  obtain ⟨s,_⟩ := b
  exact Int.not_lt_of_ge s.small v.1.large

theorem one (h : aligned S o₀ z)
    (a : W.emitted o₀ z t α₀ m₀) (b : W.emitted o₀ z t' α₁ m₁) :
    t=t' ∧ α₀=α₁ ∧ m₀=m₁ := by
  have k : t=t' ∧ α₀=α₁ ∧ relative m₀=relative m₁ := by
    rcases a with f|f <;> rcases b with d|d
    · exact W.far_unique h f d
    · exact False.elim (W.incompatible f d)
    · exact False.elim (W.incompatible d f)
    · exact W.near_unique f d
  exact ⟨k.1,k.2.1,unique k.2.2⟩

def closure (o : Option (Survey A)) (z : Int) (b : S.tag × Out p M V × TPoint W.Ys) :=
  ∃ a, o=some a ∧ W.emitted a z b.1 b.2.1 b.2.2

def selected (o : Option (Survey A)) (z : Int) : Option (S.tag × Out p M V × TPoint W.Ys) :=
  if h : ∃ v, W.closure o z v then some (Classical.choose h) else none

def terminal (send : TPoint W.Ys → B) (z : Int) (o : Option (Survey A)) :
    Pulse.Extra (Call p M V) V B M K.n :=
  (W.selected o z).map fun b => direct S b.1 b.2.1 (some (send b.2.2))

def calls (send : TPoint W.Ys → B)
    (mark : Option (Pulse.Directed (Call p M V) V B)) (z : Int) (o : Option (Survey A)) :
    Station.Calls p M V B K.n :=
  ⟨mark,informed C₀ N B z o,W.terminal send z o⟩

theorem chosen (yes : W.selected u₀ z=some (t,α₀,m₀)) :
    ∃ o, u₀=some o ∧ W.emitted o z t α₀ m₀ := by
  unfold selected at yes
  split at yes
  next h =>
    have v : W.closure u₀ z (t,α₀,m₀) := (Option.some.inj yes) ▸ choose_spec h
    exact v
  next => contradiction

theorem responds (a : W.emitted o₀ z t α₀ m₀) (good : aligned S o₀ z) :
    W.selected (some o₀) z=some (t,α₀,m₀) := by
  have key : ∃ v, W.closure (some o₀) z v := ⟨(t,α₀,m₀),_,rfl,a⟩
  rw [selected,dite_eq_left key]
  obtain ⟨v,e,h⟩ := choose_spec key
  cases Option.some.inj e
  obtain ⟨b,c,d⟩ := W.one good h a
  exact congrArg some (Prod.ext b (Prod.ext c d))

theorem output (send : TPoint W.Ys → B) (good : aligned S o₀ z)
    (a : W.Far o₀ z t α₀ w ∨ W.NearHit o₀ z t α₀ w) :
    ∃ v, relative v=w ∧ W.terminal send z (some o₀)=some (direct S t α₀ (some (send v))) := by
  have range : -1000*W.Ys≤w ∧ w≤1000*W.Ys := by
    have := W.wide;have := W.size
    rcases a with ⟨_,_,_,p,_⟩ | ⟨_,_,d,_,_,k,_,e⟩
    · obtain ⟨l,r,_⟩ := p.1.position;omega
    · have := k.ticket.2.1;have := k.ticket.2.2.1;omega
  obtain ⟨v,e⟩ := encode _ range.1 range.2
  have h : W.emitted o₀ z t α₀ v := by rw [emitted,e];exact a
  refine ⟨v,e,?_⟩
  rw [terminal,W.responds h good];rfl

end Circuit
end
end GSH.Terminal
