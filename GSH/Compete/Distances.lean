module

public import GSH.Correspond.Fast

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

open Mix.Tiles
variable {screen : Grid} {span : Int} {ζ : Int → Int} {c₁ x₂ : Int}

theorem floor_gap (pos : 0<q) (lo : -Z≤x-y) (hi : x-y≤Z) :
    -Z≤x/q-y/q ∧ x/q-y/q≤Z := by
  have x₀ := Int.emod_nonneg x (Int.ne_of_gt pos)
  have y₀ := Int.emod_nonneg y (Int.ne_of_gt pos)
  have x₁ := Int.emod_lt_of_pos x pos
  have y₁ := Int.emod_lt_of_pos y pos
  have a := Int.emod_add_mul_ediv x q
  have b := Int.emod_add_mul_ediv y q
  have h := Int.mul_le_mul_of_nonneg_right (show 1≤q by omega) (show 0≤Z by omega)
  rw [Int.one_mul] at h
  constructor
  · apply Classical.byContradiction;intro u
    have := Int.mul_le_mul_of_nonneg_left (show x/q+Z+1≤y/q by omega) (Int.le_of_lt pos)
    rw [Int.mul_add,Int.mul_add,Int.mul_one] at this;omega
  · apply Classical.byContradiction;intro u
    have := Int.mul_le_mul_of_nonneg_left (show y/q+Z+1≤x/q by omega) (Int.le_of_lt pos)
    rw [Int.mul_add,Int.mul_add,Int.mul_one] at this;omega

theorem compatible (scope : W.Scope (j:=j) o₀ x z r c₀ v e none)
    (size : 2*π.d≤π.Z)
    (signal : N.trigger ((o₀.span-W.reach)/o₀.q) t) :
    N.banOrd ((r-c₀)/j.q) := by
  have e₀ : e=0 := scope.origin
  have p := scope.nominal
  rw [e₀,Int.zero_mul] at p
  exact CountClock.Machine.ordinary (scope.reading.test.mp signal)
    (floor_gap j.pos (by omega) (by omega))

end Circuit
end
end GSH.Terminal
