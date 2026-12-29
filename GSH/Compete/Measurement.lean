module

public import GSH.Compete.Sides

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

def overhang (j : Pitch π) (r c₀ y α : Int) := r-c₀-j.q*y+α

theorem covered
    (src : Inlet C₁ N W.reg j g W.step x left c₀ i v e α h a₁) :
    r-left-overhang j r c₀ y₀ α=j.q*(a₁.face.age N.s+y₀) := by
  have d := src.actual.cut;have t := src.actual.measured
  unfold overhang
  rw [Int.mul_add];omega

theorem measured
    (src : Inlet C₁ N W.reg j g W.step x left c₀ i v e α h a₁)
    (rep : o₀.represent N j (r-(x+z)))
    (alert : N.trigger ((o₀.span-W.reach)/o₀.q) t)
    (range : -π.Z≤overhang j r c₀ y₀ α-(x-left+z)-W.reach ∧
      overhang j r c₀ y₀ α-(x-left+z)-W.reach≤π.Z) :
    N.banPair y₀ t i := by
  have m := W.covered (r:=r) (y₀:=y₀) src
  obtain ⟨n,v,g⟩ := W.normalize rep alert
    (m:=a₁.face.age N.s+y₀) (d:=0) (by rw [Int.zero_mul];omega) range
  rw [←src.tag]
  exact CountClock.Machine.positive v src.actual.valid src.actual.high (by omega)

theorem count_received
    (src : Inlet C₁ N W.reg j g W.step x left c₀ i v e α h a₁)
    (contact : N.Contact m pad (.long a₁) (.long w₁)) :
    r-left-overhang j r c₀ (w₁.face.age N.s) α=
      j.q*m+(-pad)*(j.q*N.s.period) := by
  have e : m=a₁.face.age N.s+w₁.face.age N.s+pad*N.s.period := contact.count
  rw [W.covered src,e,Int.mul_add j.q _ (pad*N.s.period),Int.neg_mul,Int.mul_left_comm j.q pad]
  omega

theorem receiving
    (src : Inlet C₁ N W.reg j g W.step x left c₀ i v e α h a₁)
    (target : Outlet C₁ N W.reg j g W.step r c₀ i h' w₁)
    (l : S.F.L i v) (right : S.F.R i y)
    (contact : N.Contact m pad (.long a₁) (.long w₁))
    (time : o₀.represent N j (r-(x+(v+y))))
    (enough : o₀.informed=true ∨ N.action j (r-(x+(v+y)))
      (pairedScreen C₀ i) .absent (fun _ => True)=none)
    (near : -π.Z≤overhang j r c₀ (w₁.face.age N.s) α-(x-left+(v+y)) ∧
      overhang j r c₀ (w₁.face.age N.s) α-(x-left+(v+y))≤π.Z) :
    W.Confirm C₁ o₀ j g x left r c₀ v e y α m (overhang j r c₀ (w₁.face.age N.s) α)
      pad (-pad) i h h' a₁ w₁ :=
  ⟨src,target,l,right,contact,time,enough,W.count_received src contact,near⟩

end Circuit
end
end GSH.Terminal
