module

public import GSH.Terminal.Ticket

@[expose] public section

/-!
The measured parameters used by the terminal rules.
The common observation scale can be enlarged after the
positive-lift registry has been chosen.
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

variable {B : Type} {o₀ : Survey A} {u₀ : Option (Survey A)}

variable {k' v' δ' : Int}

structure Circuit (L : Orbit.Lamp A) (C₀ : Equipment S D L.Q)
    (N : CountClock.Machine π I Y c) where
  num : Int
  reach : Int
  step : Int
  Ys : Int
  reg : Pilot.Registry S.tag num S.F.N
  base : Pilot.Basis (B:=S.B) reg step π.B
  spread : 10*G.D<L.Q
  long : S.F.N≤step
  tower : 600*Ys<step
  wide : π.d≤Ys
  high : S.F.N≤π.d

def center (S : Station K G) (z v : Int) :=
  50*(v+S.B.top z)<S.F.N ∧ -S.F.N<50*(v+S.B.top z)

theorem centered (S : Station K G) (z : Int) : center S z (-z) := by
  have : 0≤z-S.B.top z ∧ 1000*(z-S.B.top z)<S.F.N := S.B.estimate z
  have := S.F.toFrame.positive
  unfold center
  omega

theorem diameter (h : center S z x) (l : center S z y) :
    25*(x-y)<S.F.N ∧ 25*(y-x)<S.F.N := by
  unfold center at *
  omega

def hitNear (S : Station K G) (o : Survey A) (z x : Int) :=
  center S z x ∧ S.B.Same z (o.head x)

def aligned (S : Station K G) (o : Survey A) (z : Int) :=
  o.head (-z)=z ∧
   ∀ x y, center S z x → center S z y →
    o.head x/G.D=o.head y/G.D → x-y<10*G.D

theorem true_hit (h : aligned S o₀ z) : hitNear S o₀ z (-z) :=
  ⟨centered _ _,by rw [h.1];exact ⟨rfl,rfl⟩⟩

namespace Circuit
variable (C' : Circuit L C₀ N)

theorem size : 0<S.F.N ∧ G.D>0 ∧ 0<π.d ∧ 0<C'.Ys :=
  ⟨S.F.toFrame.positive,G.pos,Int.lt_of_lt_of_le S.F.toFrame.positive C'.high,
    Int.lt_of_lt_of_le (Int.lt_of_lt_of_le S.F.toFrame.positive C'.high) C'.wide⟩

theorem large_step : 2*(4*π.d)<C'.step := by
  have := C'.tower;have := C'.wide;have := C'.size;omega

theorem small_step : 2*(300*C'.Ys)<C'.step := by have := C'.tower;omega

def guess (δ w u : Int) := C'.reach+δ+w-u

theorem guess_eq (lift : r-(x+z+C'.reach)=k*C'.step+δ)
    (cut : r+w=x+u+k*C'.step) :
    C'.guess δ w u= -z := by unfold guess;omega

end Circuit
end
end GSH.Terminal
