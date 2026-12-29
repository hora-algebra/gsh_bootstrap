module

public import GSH.Dispatch.Small
public import GSH.Pilot.Positive

@[expose] public section

/-!
Wide periodic interval. Every class admits a representative
at a safe distance. Every large lift of the auxiliary count
into the interior is usable from the angular side.
-/
set_option autoImplicit false
namespace GSH.Dispatch
open Mixed Mixed.PacketSpec
open scoped Classical
noncomputable section
variable {A M V H : Type} {T : Avoider.Action A M V} {p : Param}
  {U : Beacon.Tables p} {n : Nat} {D : Beacon.Ports U n}
open Pulse High Scan Pinning PowerTrials
variable {E : Type} {K : Service T p} {P : Config E K.n K.τ}
  {a z x y r ρ δ m : Int} {f h : High.Line A}
namespace Station
variable (S : Station K P) (c : Calls p M V H K.n)
  {i : In p V} {o : Out p M V} {t t' : S.tag} {point : Option H}
variable {L : Orbit.Lamp A} {a₀ : Orbit.Factors L} {C : Clock D a₀}
  {J : Instructions D M V} {j : P.J} {family : Family K.n}
  {veto display : Int → Prop} {W : Assembly.Protection S.B veto display}
  {d b u l q κ o : Int} {g : High.Line A} {a₁ : P.B}
  {point₀ : PowerTrials.Point S.B z}
  {draft : S.B.Draft z (.ordinary family) j a₁ u}
  {plan : S.selected c j (shift f x) z family}
open Pilot
variable {role : Physical.Role K.n} {Q : S.tag → Int → Int → Prop}
    {mode : Mode S.B role m} {α v w y' iso : Int}
    {extraDraft : S.B.Draft z role j a₁ o}
    {batch : Pilot.Launch (S.X.atKey j) extraDraft a₀ f m q d x l r v α}
    {s : Fin n} {idx : Fin P.copies}
open Mix.Residues
variable {I : Type} {num step W₀ left : Int} {R : Registry I num S.F.N}
    {cost : Nat} {nom era : Int}

def margin (L : Orbit.Lamp A) (d num : Int) := 100*(d+L.k+12*L.b+num+1)

structure Runway (L : Orbit.Lamp A) (d num x l r : Int) : Prop where
  fit : S.F.N≤d
  width : max x l + 3*margin L d num ≤ r

namespace Runway
variable {S} (span : S.Runway L d num x l r)
    (common : Common a₀ d K.τ num) (pos : 0<q) (short : q≤d)
include span common pos short

theorem bounds :
    0<S.F.N ∧ S.F.N≤d ∧ K.τ*q≤num ∧ 0<num ∧
    30*S.F.N+2*d+L.k+12*L.b+4*num<margin L d num := by
  have qτ := Int.le_of_dvd common.positive (common.all q pos short)
  rw [Int.mul_comm q] at qτ
  have := L.kp
  have := L.bp
  have := common.positive
  have := span.fit
  have := S.F.toFrame.positive
  unfold margin
  omega

theorem hop (early : max x l + margin L d num ≤ w)
    (late : w + margin L d num ≤ r) :
    x+S.F.N<w ∧ travel S.B L q d x l r (w-x) := by
  have := span.bounds common pos short
  have := S.width_bounds
  have := L.kp
  have := L.bp
  have := S.F.ap
  unfold Station.width at *
  unfold travel
  simp only [F] at *
  exact ⟨by omega,⟨by omega,⟨by omega,by omega⟩,by omega,by omega,by omega⟩,
    by omega,by omega⟩

theorem room (v : Int) :
    ∃ y, y%(q*K.τ)=v%(q*K.τ) ∧ y%a₀.total=v%a₀.total ∧
      l≤y-L.k-12*L.b ∧ y+q+d+L.k≤r ∧ travel S.B L q d x l r (y-x) := by
  obtain ⟨y,a,b,e⟩ := in_band common.positive (max x l + margin L d num) v
  have := span.bounds common pos short
  have := span.width
  have := L.bp
  have := L.kp
  exact ⟨y,down e (common.all _ pos short),down e common.small,
    by omega,by omega,(span.hop common pos short a (by omega)).2⟩

theorem reps (v : Int) : S.rep q x l r v := by
  obtain ⟨y,e,_,_,_,t⟩ := span.room common pos short v
  exact ⟨y-x,by rwa [show x+(y-x)=y by omega],t.1.large,t.1.warm⟩

theorem phase
    (sel : Orbit.Slot (C.demand (J.requests s) (Clock.limit L q δ)) f g q d l r K.τ v κ)
    (per : Mix.Period.Least q g) (aligned : L.Q<q → L.enters q g left) :
    ∃ α, Digit q α ∧ v%q=(left+α)%q ∧ (L.Q<q → α=κ) := by
  by_cases h : L.Q<q
  · obtain ⟨y,e,w,a,b,_⟩ := span.room common pos short v
    exact ⟨κ,(split_aligned sel h left (aligned h) per ⟨y,e,w,a,b⟩).1,
      (split_aligned sel h left (aligned h) per ⟨y,e,w,a,b⟩).2,fun _ => rfl⟩
  obtain ⟨α,b,e⟩ := split_phase pos left v
  exact ⟨α,b,e,fun a => (h a).elim⟩

end Runway
end Station
end
end GSH.Dispatch
