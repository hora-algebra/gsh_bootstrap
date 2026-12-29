module

public import GSH.Correspond.Closed

@[expose] public section

set_option autoImplicit false
namespace GSH.Terminal
noncomputable section
open Classical Mixed Mixed.PacketSpec Setup Dispatch Necklaces CountClock Wiring
variable {A M V P I J H E X Y : Type} {T : Avoider.Action A M V} {p : Param}
    {U : Beacon.Tables p} {n : Nat} {D : Beacon.Ports U n}
    {K : Service T p} {c : Nat}
variable {G : Pinning.Config E K.n K.τ} {S : Station K G}
    {f g : High.Line A} {q v x y z Q d u r δ m ℓ : Int}

variable {C : Equipment S D Q} {π : Plan J H S.tag}
    {L : Orbit.Lamp A} {a₀ : Orbit.Factors L} {clock : Clock D a₀}
    {J₀ : Instructions D M V} {role : Physical.Role K.n}
    {veto : Int → Prop} {Δ : Int → Prop}
variable {h : H} {k left α Z e num step : Int} {t : S.tag}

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

namespace Circuit
variable (W : Circuit L C₀ N)
    {b' : Int} {i' : S.tag}

variable {src : Inlet C₁ N W.reg j g W.step x left c₀ t u e α h a₁}
    {vid : TPoint W.Ys → B} {α₀ α₁ : Out p M V} {val : M}

variable {r₁ d₁ x₁ v₁ y₁ u₁ : Int} {trace : Int → Int} {opt : Option S.tag}
   {o₁ : Survey A} {j₁ : S.tag}

variable {z' : Int} {mark : Stamp L.Q} {χ : Block S L.Q}
  {s₀ : Short L.Q o₀.q o₀.phase} {s₁ : Short L.Q o₁.q o₁.phase}

namespace Confirm
variable {W} (b : W.Confirm C₁ o₀ j g x left r c₀ v e y α m tail pad drop i h h' a₁ w₁)
include b

theorem scope
    (near : 0≤W.reach ∧ W.reach≤π.d)
    (tower : 1000*W.Ys<W.step)
    (deep : 10*W.Ys≤r-c₀) :
    W.Scope (j:=j) o₀ x (v+y) r c₀ v e (some i) := by
  have rate : 0<v ∧ 1000*v<S.F.N := S.B.leftShort b.left_ok
  obtain ⟨lo,hi,_⟩ := S.F.agree b.left_ok b.right_ok
  have := W.wide;have := W.high;have := W.size
  have h := b.source.forward
  have cut := b.source.actual.cut
  have g := Int.mul_le_mul_of_nonneg_right (show 1≤e by omega) (show 0≤W.step by omega)
  rw [Int.one_mul] at g
  exact ⟨b.time,by omega,near,tower,b.source.origin,⟨lo,hi⟩,rate,cut,by omega,by omega⟩

theorem blocks (scope : W.Scope (j:=j) o₀ x (v+y) r c₀ v e (some i))
    (native : ∀ s : Short L.Q o₀.q o₀.phase, (own C₀ i).native s.typeOf)
    (deep : 10*W.Ys≤r-c₀)
    (near : -π.Z≤tail-(x-left+(v+y))-W.reach)
    (switches : ∀ δ, r-(x+(v+y)+W.reach)=e*W.step+δ →
       -(300*W.Ys)≤δ → δ≤300*W.Ys →
       GuardBook.Near S.F.N (v+y) (v+y+W.jump o₀ δ) (300*(C₀.guard.W S.B).stride)) :
    ¬W.NearHit o₀ (v+y) t α₀ w := by
  rintro ⟨s,u,δ,p,l,h,a,_⟩
  have q := scope.prior (t':=i) h (fun eq => .inr
    ⟨b.source.lift,deep,i,y,b.right_ok,native s,
      switches _ eq h.ticket.2.1 h.ticket.2.2.1⟩) a
  obtain ⟨_,e,_⟩ := q
  exact b.prohibited h.trigger e (scope.reading.1 ▸ s.small) near scope.near.1

theorem native (positive : (S.F.info i).1=.positive)
    (cycle : Mix.Period.Least j.q g)
    (epoch : o₀.phase=High.shift g r)
    (s : Short L.Q o₀.q o₀.phase) :
    (own C₀ i).native s.typeOf := by
  have path : Pattern L o₀.q o₀.phase (c₀-r) α (C₀.params i).lamp (C₀.offset i) := by
    rw [b.time.1,epoch]
    exact Pattern.covariant (by rw [show r+(c₀-r)=c₀ by omega];exact b.source.legal) cycle
  rcases path with ⟨k,p,_⟩ | ⟨big,_⟩
  · exact ⟨s.phase (c₀-r),(own_positive C₀ positive).1.trans p⟩
  · exact False.elim (Int.not_lt_of_ge s.small big)

theorem exact (positive : (S.F.info i).1=.positive)
    (cycle : Mix.Period.Least j.q g) (epoch : o₀.phase=High.shift g r)
    (scope : W.Scope (j:=j) o₀ x (v+y) r c₀ v e (some i))
    (deep : 10*W.Ys≤r-c₀)
    (near : -π.Z≤tail-(x-left+(v+y))-W.reach)
    {screen : Mix.Tiles.Grid} {span : Int}
    (grid : W.Vantage o₀ screen span x (v+y))
    (right : Receiver S screen c₀ i y)
    (raw : ∀ δ, -(300*W.Ys)≤δ → δ≤300*W.Ys →
      o₀.east (-δ)=piece S screen (r+(-δ))) :
    ¬W.NearHit o₀ (v+y) t α₀ w := by
  apply b.blocks scope (b.native positive cycle epoch) deep near
  intro δ eq l u
  apply grid.landing (k:=e) (by omega) (raw _ l u)
  exact right.physical grid.valid (by have := grid.spread;have := grid.offset;omega)
    b.left_ok (by have := scope.start;omega)

end Confirm
end Circuit
end
end GSH.Terminal
