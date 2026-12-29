module

public import GSH.Lifted.Report

@[expose] public section

/-!
Input from one delayed probe. Coordinates at the head are
relative to the anchor s rather than the origin. Thus the
observed tables are literally identical at angular equality
even when the two starts differ. At the far end all
coordinates refer to the first break r.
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

variable {h' : H} {i : S.tag} {pad drop tail : Int}

variable {Ys reach : Int}

abbrev TPoint (Y : Int) := Stamp (2000*Y)

def relative (i : TPoint Ys) : Int := i.val-1000*Ys

theorem encode (x : Int) (lo : -1000*Ys≤x) (hi : x≤1000*Ys) :
    ∃ i : TPoint Ys, relative i=x := by
  refine ⟨store (x+1000*Ys) (by omega) (by omega),?_⟩
  rw [relative,Necklaces.stored];omega

theorem unique {a b : TPoint Ys} (eq : relative a=relative b) : a=b := by
  apply Fin.ext
  unfold relative at eq;omega

/-- At a probe j=s+reach presenting a phased prefix to the
first break r. The unused parts of all tables are arbitrary.
* span represents r−s modulo order N.
* informed certifies the one-support requirement (13.9).
* later certifies lack of suppression and step≤2*(r−j).
* extra certifies the small-phase onset, I, and the source
  criterion of 15.2 for a sufficiently long slope.
* head a equals the angular scalar at s+a.
* phase and letters give the old extension and observed
  letters respectively in coordinates relative to r.
* east a equals the angular scalar at r+a.
* bare a equals the ordinary tile end minus 1 minus r+a. -/
structure Survey (A : Type) where
  q : Int
  span : Int
  informed : Bool
  later : Bool
  extra : Bool
  head : Int → Int
  phase : High.Line A
  letters : High.Line A
  east : Int → Int
  bare : Int → Int

def order (N : CountClock.Machine π I Y c) := π.height*N.s.period

theorem positive (N : CountClock.Machine π I Y c) : 0<order N :=
  Int.mul_pos (by have := π.high;omega) N.s.periodPos

theorem turn (N : CountClock.Machine π I Y c) (j : Pitch π) :
    j.q*N.s.period ∣ order N :=
  Int.mul_dvd_mul (Int.dvd_trans (Int.dvd_mul_right ..) (π.divisible _ j.pos j.size))
    (Int.dvd_refl _)

theorem width (N : CountClock.Machine π I Y c) (base : Pilot.Basis (B:=S.B) R₀ step π.B) :
    step*R₀.width∣order N :=
  Int.dvd_trans (Int.dvd_trans (Int.dvd_mul_right ..) base.factor)
    (Int.dvd_trans π.bd (Int.dvd_trans N.s.controls (Int.dvd_mul_left ..)))

end
end GSH.Terminal
