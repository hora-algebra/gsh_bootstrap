module

public import GSH.Arrivals.Large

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

namespace Circuit
variable (W : Circuit L C₀ N)
    {b' : Int} {i' : S.tag}

variable {src : Inlet C₁ N W.reg j g W.step x left c₀ t u e α h a₁}
    {vid : TPoint W.Ys → B} {α₀ α₁ : Out p M V} {val : M}

namespace Actual
variable {W} (a : W.Actual C₁ o₀ j g x z left r c₀ t u e α h a₁)
include a

theorem small_key (s : Short L.Q o₀.q o₀.phase) :
    (own C₀ t).atPhase s.typeOf (s.phase (c₀-r)) := by
  show (own C₀ t).lamp=some (s.typeOf,s.phase (c₀-r))
  rw [(own_positive C₀ a.visible.2).1]
  rcases a.checked with ⟨b,f,_⟩ | ⟨k,_,_⟩
  · exact f
  · exact False.elim (Int.not_lt_of_ge s.small k)

theorem tiny (s : Short L.Q o₀.q o₀.phase)
    (onset : o₀.extra=true)
    (limit : -(300*W.Ys)≤W.error x z r e ∧ W.error x z r e≤300*W.Ys)
    (near : -π.Z≤(r-(x+z)-W.reach)/j.q-a₁.face.age N.s ∧
      (r-(x+z)-W.reach)/j.q-a₁.face.age N.s≤π.Z) :
    ∃ χ, W.Tiny o₀ s t u (W.error x z r e) (s.phase (c₀-r)) χ := by
  obtain ⟨χ,b⟩ := C₀.guard.west_exists S.B a.visible.1.1
  exact ⟨χ,a.live,onset,a.size,a.mark limit,a.time.test.mpr (a.shift.genuine near),
    a.small_key s,b⟩

theorem small (s : Short L.Q o₀.q o₀.phase)
    (onset : o₀.extra=true)
    (limit : -(300*W.Ys)≤W.error x z r e ∧ W.error x z r e≤300*W.Ys)
    (near : -π.Z≤(r-(x+z)-W.reach)/j.q-a₁.face.age N.s ∧
      (r-(x+z)-W.reach)/j.q-a₁.face.age N.s≤π.Z)
    (right : S.F.R t' y)
    (switches : GuardBook.Near S.F.N (u+y) (z+W.jump o₀ (W.error x z r e))
      (300*(C₀.guard.W S.B).stride))
    (other : (own C₀ t').native s.typeOf →
      (¬(own C₀ t').atPhase s.typeOf (s.phase (c₀-r))) ∧
      0≤r-c₀ ∧ r-c₀<j.q ∧ Right S (o₀.bare (c₀-r)) t') :
    W.NearHit o₀ z t (S.east t') (-(W.error x z r e)) := by
  obtain ⟨χ,light⟩ := a.tiny s onset limit near
  obtain ⟨χ₁,b⟩ := C₀.guard.east_exists S.B right
  refine ⟨s,_,_,_,χ,light,?_,rfl⟩
  by_cases yin : (own C₀ t').native s.typeOf
  · obtain ⟨no,k,p,g⟩ := other yin
    exact .inr ⟨C₀.guard.true_native light.opened b yin no switches,
      _,_,⟨by have := a.time.1;omega,rfl,a.score,yin,no,g⟩,rfl⟩
  · left
    change GuardBook.Foreign _ _ _ (Dispatch.last (S.read t'))
    rw [←C₀.output t']
    exact C₀.guard.true_foreign light.opened b yin switches

end Actual
end Circuit
end
end GSH.Terminal
