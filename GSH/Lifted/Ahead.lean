module

public import GSH.Lifted.Centers

@[expose] public section

/-!
An assertion at a putative later site does not carry the
foreign-zero requirement. It still cannot displace an earlier
positive mismatch. For small periods the exclusion applies
even on agreements.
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

variable {assign : S.tag → Int → Int → Y} {schedule : S.tag → Int → S.tag → Int}
    {w : Int}

open Mix Mix.Rounding
variable {y₀ a p₀ j₀ c₀ v₀ ρ κ w₀ l₀ d₀ : Int}
    {t' : S.tag} {b₀ : Bool} {Y₀ : S.tag → Prop}

variable {prior : Option S.tag}

structure Ahead (R₀ : Pilot.Registry S.tag num S.F.N)
    (step r c₀ k v₀ : Int) (t : S.tag) (δ : Int) (prior : Option S.tag) : Prop where
  report : Guards.Proposal R₀.book R₀.m k t δ
  past : Guards.Origin R₀.book R₀.m v₀ prior
  strict : v₀<k
  near : Near step (r-c₀) (k-v₀)

theorem ahead
    (proposal : Guards.Proposal R₀.book R₀.m k t δ)
    (earlier : Guards.Origin R₀.book R₀.m v₀ prior)
    (err : -a≤r-j₀-k*step ∧ r-j₀-k*step≤a)
    (nom : -b≤j₀+v₀*step-c₀ ∧ j₀+v₀*step-c₀≤b)
    (long : 2*(a+b)<step) (past : v₀<k) :
    Ahead R₀ step r c₀ k v₀ t δ prior :=
  ⟨proposal,earlier,past,(Rounding.relative_lift err nom long past).1.near⟩

namespace Ahead
variable (h₀ : Ahead R₀ step r c₀ k v₀ t δ prior)
include h₀

theorem large (check : permit N R₀ false t' y step (r-c₀)) :
    some t'=prior :=
  CountClock.Machine.large_correct
    (check _ (Int.sub_pos_of_lt h₀.strict) h₀.near) (h₀.report.global.sub h₀.past.code)

theorem small (check : permit N R₀ true t' y step (r-c₀)) :
    ∃ f, prior=some f ∧ ¬N.banPair y t f :=
  CountClock.Machine.small_shifted
    (check _ (Int.sub_pos_of_lt h₀.strict) h₀.near) (h₀.report.global.sub h₀.past.code)

theorem shifted (check : permit N R₀ b₀ t' y step (r-c₀)) :
    ∃ f, prior=some f := by
  cases b₀ with
  | false => exact ⟨_,(h₀.large check).symm⟩
  | true =>
    obtain ⟨f,e,_⟩ := h₀.small check
    exact ⟨f,e⟩

theorem conflict (check : permit N R₀ true t' y step (r-c₀))
    (earlier : N.Left a₁) (tag : N.name a₁.tag=.inr h) (align : prior=some (π.tag h))
    (armed : N.trigger m t) (near : -π.Z≤m-a₁.face.age N.s-y ∧ m-a₁.face.age N.s-y≤π.Z) :
    False := by
  obtain ⟨f,e,u⟩ := h₀.small check
  rw [Option.some.inj (e.symm.trans align)] at u
  exact u (CountClock.Machine.positive armed earlier tag near)

end Ahead
end
end GSH.Wiring
