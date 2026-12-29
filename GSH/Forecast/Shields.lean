module

public import GSH.Forecast.Strict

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

variable {r₁ d₁ x₁ v₁ y₁ u₁ : Int} {trace : Int → Int} {opt : Option S.tag}
   {o₁ : Survey A} {j₁ : S.tag}

/-- Right test at an unshifted extra. zeta is indexed from this
receiver's physical position, y is its individually signed distance. -/
def delta (zeta : Int → Int) (y d : Int) :=
  zeta (y+W.reach+d*W.step)-zeta (y+W.reach)

def tight (rem d : Int) :=
  0<d ∧ Rounding.Near W.step rem d ∧
    -(500*W.Ys)≤rem-d*W.step ∧ rem-d*W.step≤500*W.Ys

def watch (zeta : Int → Int) (rem y : Int) (j : Int) :=
  ∃ d, W.tight rem d ∧ W.delta zeta y d=j

def bank (trace : Int → Int) (x z r : Int) (j : Int) :=
  ∃ d, Wiring.centers S.F.N W.step x r d ∧
    trace (x+z+W.reach+d*W.step)-trace (x+z+W.reach)=j

theorem bank_size (trace : Int → Int) (x z r : Int) :
    Mix.Small (W.bank trace x z r) 2 :=
  (Wiring.two_centers W.long x r).image
    (fun d => trace (x+z+W.reach+d*W.step)-trace (x+z+W.reach))

def shield (zeta : Int → Int) (rem y : Int) (t' : S.tag)
    (s : Short L.Q q g) (b : Int) :=
  C₀.guard.survives S.B (z:=y) (W.watch zeta rem y) s.typeOf (s.phase b) t' 0

theorem restores {zeta : Int → Int}
    (cut : c₀=x+v) (raw : Digit S.F.N v) (sum : v+y=z)
    (a : zeta (y+W.reach)=trace (c₀+(y+W.reach)))
    (b : ∀ i, -(505*W.Ys)≤i-r ∧ i-r≤505*W.Ys → zeta (i-c₀)=trace i)
    (short : -π.d≤y+W.reach ∧ y+W.reach≤2*π.d)
    (h : W.watch zeta (r-c₀) y d) :
    W.bank trace x z r d := by
  obtain ⟨b',n,rfl⟩ := h
  refine ⟨b',⟨v,c₀,0,b',raw,by rw [Int.zero_mul];omega,n.2.1,by omega⟩,?_⟩
  have q : (x+z+W.reach+b'*W.step)-c₀=y+W.reach+b'*W.step := by omega
  have p : x+z+W.reach=c₀+(y+W.reach) := by omega
  have hi := n.2.2;have := W.wide;have := W.size
  rw [delta,←q,b _ (by omega),a,p]

theorem raised {zeta : Int → Int} {pre : Header D M V → Prop}
    (s : Short L.Q q g)
    (cut : c₀=x+v) (raw : Digit S.F.N v) (sum : v+y=z)
    (a : zeta (y+W.reach)=trace (c₀+(y+W.reach)))
    (b : ∀ i, -(505*W.Ys)≤i-r ∧ i-r≤505*W.Ys → zeta (i-c₀)=trace i)
    (short : -π.d≤y+W.reach ∧ y+W.reach≤2*π.d)
    (adequate : C₀.accepted s x z (W.bank trace x z r) pre t' v v₁) :
    W.shield zeta (r-c₀) y t' s c₀ := by
  have d := adequate.2.2
  refine ⟨d.1,cut.symm ▸ d.2.1,?_⟩
  intro l h j n
  rw [cut]
  exact d.2.2 l (by rw [←sum,show v+y-v=y-0 by omega];exact h)
    j (W.restores cut raw sum a b short n)

end Circuit
end
end GSH.Terminal
