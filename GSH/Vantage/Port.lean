module

public import GSH.Vantage.Slot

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

open Mix.Tiles
variable {screen : Grid} {period span : Int} {z₁ z₂ b₁ b₂ a₂ b₃ δ₁ η : Int}

def port (S : Station K G) (bare : Int → Int) :=
  booth S bare (fun i => bare (i+bare i+1)= -1)

theorem port_valid (valid : Valid S.F.N span screen)
    (h : ∀ i, -S.F.N<10*i → i≤2*S.F.N → trace i=raw S screen (c₀+i)) :
    port S trace t y ↔ Receiver S screen c₀ t y := by
  apply table (h:=fun i near => h i near.1 (by have := near.2;have := valid.pos;omega))
  intro i near
  have b := valid.bounds (c₀+i)
  have c : trace i=raw S screen (c₀+i) :=
    h i near.1 (by have := near.2;have := valid.pos;omega)
  have eq : c₀+(i+trace i+1)=top S.F.N screen (c₀+i) := by rw [c,raw];omega
  have a := near.1;have q := near.2
  unfold top at eq
  rw [h (i+trace i+1) (by omega) (by omega),eq,raw,top]
  constructor
  · intro d
    have eq := valid.eq_start (x:=(screen (c₀+i)).start+S.F.N)
      (y:=c₀+i) (by omega)
    have ext := valid.inside ((screen (c₀+i)).start+S.F.N)
    rw [eq] at ext
    have bit := valid.bit (c₀+i)
    unfold Tile.contains Tile.finish at ext;omega
  · intro ext
    rw [valid.same (c₀+i) _ (by unfold Tile.contains Tile.finish;omega)]
    omega

theorem required (valid : Valid S.F.N span screen)
    (left : S.F.L t v) (right : S.F.R t y)
    (atc : c₀=x+v) (sum : v+y=piece S screen x)
    (forced : v+y=G.D-1 → S.F.tail t=true)
    (h : ∀ i, -S.F.N<10*i → i≤2*S.F.N → trace i=raw S screen (c₀+i)) :
    port S trace t y :=
  (port_valid valid h).mpr (Receiver.intended valid left right atc sum
    (fun m => forced (sum.trans (finalPosition S m))))

theorem repeated_offer (valid : Valid S.F.N span screen)
    (left : S.F.L t v) (right : S.F.R t y)
    (atc : c₀=x+v+e*W.step) (sum : v+y=piece S screen x)
    (forced : v+y=G.D-1 → S.F.tail t=true)
    (translated : screen (x+e*W.step)=(screen x).move (e*W.step))
    (h : ∀ i, -S.F.N<10*i → i≤2*S.F.N → trace i=raw S screen (c₀+i)) :
    port S trace t y :=
  required valid left right (show c₀=x+e*W.step+v by omega)
    (sum.trans (distance_move G.D S.F.N translated).symm) forced h

end Circuit
end
end GSH.Terminal
