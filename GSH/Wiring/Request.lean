module

public import GSH.Wiring.Dispatch

@[expose] public section

/-!
Choice of low tags after an actual witnessed angular offer.
No use is made of any particular width after the bottom data.
-/
set_option autoImplicit false
namespace GSH.Wiring
noncomputable section
open Classical Mixed Mixed.PacketSpec Setup Dispatch Necklaces CountClock
variable {A M V P R I J H E X Y : Type} {T : Avoider.Action A M V} {p : Param}
    {U : Beacon.Tables p} {n : Nat} {D : Beacon.Ports U n}
    {K : Service T p} {c : Nat}
variable {G : Pinning.Config E K.n K.τ} {S : Station K G}
    {f g : High.Line A} {q v x y z Q d u r δ m ℓ : Int}

variable {C : Equipment S D Q} {π : Plan J H S.tag}
    {L : Orbit.Lamp A} {a₀ : Orbit.Factors L} {clock : Clock D a₀}
    {J₀ : Instructions D M V} {role : Physical.Role K.n}
    {veto display : Int → Prop} {Δ : Int → Prop}
variable {h : H} {k b left α Z e num step : Int} {t : S.tag}

variable {C₀ : Equipment S D L.Q}
    {N : CountClock.Machine π I Y c} {j : Pitch π} {R₀ : Pilot.Registry S.tag num S.F.N}
    {C₁ : Harness C₀ π} {s t₀ : Screen} {aux : Y}
    {a₁ w₁ : N.Arm} {k₀ : Nat} {H₀ : Header D M V}

variable {name : Call p M V}
    {φ : Option (Necklaces.Name L.Q A × Stamp L.Q)} {o : Option (Stamp L.Q)}
    {C₂ : Field N j L num x z left ℓ r m}

structure Request {C₀ : Equipment S D L.Q} {π : Plan J H S.tag}
    (C₁ : Harness C₀ π) (N : CountClock.Machine π I Y c)
    (j : Pitch π) (x left m u α v : Int) (aux : Y)
    (t : S.tag) (h : H) (a₁ w₁ : N.Arm) : Prop where
  tag : π.tag h=t
  pitch : π.pitch h=j.q
  lead : C₁.lead h=x-left
  nominal : C₁.nominal h=u
  phase : C₁.phase h=α
  offer : N.Positioned m v h a₁ w₁
  data : (N.data a₁.tag).extras=aux

theorem Armed.informed (a : Armed C₀ N j g x z left r m α s t₀ name t)
    (C₁ : Harness C₀ π) :
    s.permits (π.informed t).1 (π.informed t).2 ∧
    t₀.permits (π.informed t).1 (π.informed t).2 := by
  rw [C₁.informed]
  exact ⟨a.registered.east,a.registered.west⟩

theorem Armed.lower (a : Armed C₀ N j g x z left r m α s t₀ name t)
    (C₁ : Harness C₀ π) (b : Field N j L num x z left ℓ r m)
    (d : Digit j.q α) (w : Digit S.F.N u) (space : 9<c) (v : Int) (aux : Y) :
    ∃ h a₁ w₁, Request C₁ N j x left m u α v aux t h a₁ w₁ := by
  obtain ⟨h,z₀,k,y₁,y₂,y₃,y₄⟩ := b.pack C₁ t d w
  obtain ⟨l,r,q,e⟩ := N.high_offer space m b.long b.short h y₄ v
    (by rw [z₀,C₁.plain];exact a.plain)
    (by rw [Plan.tinted,z₀,C₁.exposure];exact a.registered.shade)
    (by rw [Plan.exposed,z₀,C₁.exposure];exact a.registered.guard.1)
    (by intro _;rw [z₀,C₁.informed];exact a.registered.unoccupied) aux
  exact ⟨h,l,r,z₀,k,y₁,y₂,y₃,q,e⟩

namespace Request
variable (u₁ : Request C₁ N j x left m u α v aux t h a₁ w₁)
include u₁

theorem accepted (a : Armed C₀ N j g x z left r m α s t₀ name t)
    (B : Mix.Addresses.Book S.tag) (k m' : Int)
    (free : ¬B.loss k 0 t)
    (atK : Mix.Carry.Close B.order m' (k-B.addr t) 0) :
    N.accept B (decide (j.q≤L.Q)) t (w₁.face.age N.s) m' := by
  rw [←u₁.tag] at free atK ⊢
  have hit := a.registered.guard
  exact CountClock.Machine.accepted hit u₁.offer.left u₁.offer.primary
    (by rw [Plan.exposed,u₁.tag,C₁.exposure]) u₁.offer.exact atK free

theorem made (e : Int)
    (hit : x+u+e=left+j.q*a₁.face.age N.s+α) :
    N.Placement j a₁ h x u e (x+u+e) left α := by
  refine ⟨u₁.offer.left,u₁.offer.primary,u₁.pitch,?_,rfl,hit⟩
  rw [C₁.offset,u₁.phase,u₁.lead,u₁.nominal]

theorem enough (a : Armed C₀ N j g x z left r m α s t₀ name t)
    (b : Field N j L num x z left ℓ r m)
    (d : Digit j.q α) (w : Digit S.F.N u)
    (hit : x+u+e=left+j.q*a₁.face.age N.s+α) :
    N.sufficient j (r-(x+u+e))
      (if π.plain t then none else some (π.informed t).1) (C₀.label t).banned := by
  rw [a.registered.banned]
  apply CountClock.Machine.Transport.sufficient
  rw [←u₁.tag]
  obtain ⟨_,i,k⟩ := b.near _ _ d w
  have l := u₁.made e hit
  cases c' : π.plain (π.tag h)
  · exact l.transport c' i _
  · exact l.transparent c' (by omega) _ _

end Request
end
end GSH.Wiring
