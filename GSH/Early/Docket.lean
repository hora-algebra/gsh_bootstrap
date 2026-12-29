module

public import GSH.Terminal.Result

@[expose] public section

/-! A terminal chronicle over symbols fixed before the count clock.
No view carries a raw digit or a count-clock tag, even as domain
of a function. -/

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




abbrev Docket (S : Station K G) :=
  (Stamp S.F.N → Option S.tag) × (S.tag → Bool)

def quietDocket (S : Station K G) : Docket S := (fun _ => none, fun _ => false)

structure Early (L : Orbit.Lamp A) (C₀ : Equipment S D L.Q) where
  num : Int
  reach : Int
  step : Int
  Ys : Int
  reg : Pilot.Registry S.tag num S.F.N
  d : Int

def Circuit.early (W : Circuit L C₀ N) : Early L C₀ :=
  ⟨W.num,W.reach,W.step,W.Ys,W.reg,π.d⟩

namespace Early
variable (E₀ : Early L C₀)
def horizon := E₀.step*E₀.reg.width

include E₀
theorem listed : GSH.Listed (Docket S) := by
  have h : GSH.Listed S.tag := ⟨E₀.reg.list,E₀.reg.all⟩
  exact (Stages.listed_pi (Listed.fin _) (fun _ => h.opt)).prod
    (Stages.listed_pi h (fun _ => Multiple.bools))
end Early

namespace Circuit
variable (W : Circuit L C₀ N)

def record (j : Pitch π) (n : Int) : Docket S :=
  ((fun s => N.action j n (cover C₀ s.val) .absent (fun _ => True)),
    fun t => decide (N.trigger ((n-W.reach)/j.q) t))

theorem horizon_pos : 0<W.early.horizon :=
  Int.mul_pos W.base.sp W.reg.positive

end Circuit
end
end GSH.Terminal
