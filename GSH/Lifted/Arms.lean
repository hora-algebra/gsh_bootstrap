module

public import GSH.Lifted.Ahead

@[expose] public section

/-!
Unilateral assertions about a positive arm. Lead, nominal
length and phase are checked on the left. The receiver does
not test that these fields have their guessed values.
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


def omitGroup (π : Plan J H S.tag) (t : S.tag) :=
  if π.plain t then none else some (π.informed t).1

structure Inlet {C₀ : Equipment S D L.Q} {π : Plan J H S.tag}
    (C₁ : Harness C₀ π) (N : CountClock.Machine π I Y c)
    (R₀ : Pilot.Registry S.tag num S.F.N) (j : Pitch π) (g : High.Line A)
    (step x left c₀ : Int) (t : S.tag) (u e α : Int) (h : H) (a₁ : N.Arm) : Prop where
  phase : Digit j.q α
  nominal : Digit S.F.N u
  forward : 0<e
  lift : Guards.Lift R₀.book R₀.m e t u
  tag : π.tag h=t
  lead : C₁.lead h=x-left
  displacement : C₁.nominal h=u
  orient : C₁.phase h=α
  actual : N.Placement j a₁ h x u (e*step) c₀ left α
  legal : Pattern L j.q g c₀ α (C₀.params t).lamp (C₀.offset t)

structure Outlet {C₀ : Equipment S D L.Q} {π : Plan J H S.tag}
    (C₁ : Harness C₀ π) (N : CountClock.Machine π I Y c)
    (R₀ : Pilot.Registry S.tag num S.F.N) (j : Pitch π) (g : High.Line A)
    (step r c₀ : Int) (t : S.tag) (h : H) (w₁ : N.Arm) : Prop where
  valid : N.Right w₁
  name : N.name w₁.tag=.inr h
  tag : π.tag h=t
  legal : ∃ α, Pattern L j.q g c₀ α (C₀.params t).lamp (C₀.offset t)
  colors : N.sufficient j (r-c₀) (omitGroup π t) (C₀.label t).banned
  veto : permit N R₀ (decide (j.q≤L.Q)) t (w₁.face.age N.s) step (r-c₀)

theorem Flight.physical
    (F : Flight C₁ N R₀ j g x z left r m step s t₀ name assign
      (centers S.F.N step x r) t u w α e h a₁ w₁) :
    Inlet C₁ N R₀ j g step x left (x+w) t u e α h a₁ ∧
      Outlet C₁ N R₀ j g step r (x+w) t h w₁ := by
  obtain ⟨_,k⟩ := F.supplied
  exact ⟨⟨F.phase,F.nominal,F.forward,F.lift,k.tag,k.lead,k.nominal,k.phase,F.actual,F.legal⟩,
    ⟨k.offer.right,k.offer.other,k.tag,⟨α,F.legal⟩,F.colors,F.permitted⟩⟩

namespace Inlet
variable {h' : H} {i : S.tag}
variable (src : Inlet C₁ N R₀ j g step x left c₀ t u e α h a₁)
include src

theorem origin : Guards.Origin R₀.book R₀.m e (some t) := ⟨u,src.lift⟩

theorem inform (s₀ : Int) (leftBound : -π.Z≤α-(s₀-left) ∧ α-(s₀-left)≤π.Z)
    (short : -π.Z≤u-(s₀-x) ∧ u-(s₀-x)≤π.Z) (r : Int) :
    N.transport j (r-s₀) (r-c₀) (omitGroup π t) := by
  rw [omitGroup,←src.tag]
  cases w : π.plain (π.tag h)
  · exact src.actual.transport w leftBound r
  · exact src.actual.transparent w short r _

theorem genuine (near : -π.Z≤m-a₁.face.age N.s ∧ m-a₁.face.age N.s≤π.Z) :
    N.trigger m t := by
  rw [←src.tag]
  exact src.actual.valid.trigger src.actual.high near

theorem lifted (o : Outlet C₁ N R₀ j g step r c₀ t' h' w₁)
    (later : Ahead R₀ step r c₀ k e i δ (some t))
    (near : -π.Z≤m-a₁.face.age N.s-w₁.face.age N.s ∧
      m-a₁.face.age N.s-w₁.face.age N.s≤π.Z)
    (armed : j.q≤L.Q → N.trigger m i) : L.Q<j.q ∧ t'=t := by
  have h := o.veto
  by_cases b : j.q≤L.Q
  · rw [decide_eq_true b] at h
    exact False.elim (later.conflict h src.actual.valid src.actual.high
      (congrArg some src.tag.symm) (armed b) near)
  · rw [decide_eq_false b] at h
    exact ⟨Int.lt_of_not_ge b,Option.some.inj (later.large h)⟩

end Inlet
end
end GSH.Wiring
