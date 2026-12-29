module

public import GSH.Shelter.Stationary

@[expose] public section

set_option autoImplicit false
namespace GSH.Terminal
noncomputable section
open Classical Mixed Mixed.PacketSpec Setup Dispatch Necklaces CountClock Wiring
variable {A M V P I J H E X Y : Type} {T : Avoider.Action A M V} {p : Param}
    {U : Beacon.Tables p} {n : Nat} {D : Beacon.Ports U n}
    {K : Service T p} {c : Nat}
variable {G : Pinning.Config E K.n K.τ} {S : Station K G}
    {f g : High.Line A} {q v x y z Q d r δ m ℓ : Int}

variable {C : Equipment S D Q} {π : Plan J H S.tag}
    {L : Orbit.Lamp A} {a₀ : Orbit.Factors L} {clock : Clock D a₀}
    {J₀ : Instructions D M V} {role : Physical.Role K.n}
    {veto : Int → Prop} {Δ : Int → Prop}
variable {k left α Z e num step : Int} {t : S.tag}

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

variable {vid : TPoint W.Ys → B} {α₀ α₁ : Out p M V} {val : M}

variable {r₁ d₁ x₁ v₁ y₁ u₁ : Int} {trace : Int → Int} {opt : Option S.tag}
   {o₁ : Survey A} {j₁ : S.tag}

variable {z' : Int} {mark : Stamp L.Q} {χ : Block S L.Q}
  {s₀ : Short L.Q o₀.q o₀.phase} {s₁ : Short L.Q o₁.q o₁.phase}

open Mix.Tiles
variable {screen : Grid} {span : Int} {ζ : Int → Int} {c₁ x₂ : Int}

variable {good : Int → Prop} {f' g' : High.Line A} {pitch : Pitch π}
    {len len' dist mark₀ mark₁ : Int} {family : High.Family K.n}

open Mix.Period

variable {cmd : Station.Calls p M V B K.n}
   {display : Int → Prop}


variable {live : Int → Prop} {u' v' v₂ a₀' qa y' δ₀ : Int}

variable {v₀' v₁' : Int} {γ : H} {ℓ' : Int}


structure Movement (C₁ : Harness C₀ π) (j : Pitch π) (g : High.Line A)
    (x z left r m : Int) (name : Call p M V) (assign : S.tag → Int → Int → Y)
    (t : S.tag) (v w α e : Int) (γ : H) (a₁ w₁ : N.Arm) : Prop extends
    Flight C₁ N W.reg j g x z left r m W.step (cover C₀ z) .absent name assign
      (Wiring.centers S.F.N W.step x r) t v w α e γ a₁ w₁ where
  source : Inlet C₁ N W.reg j g W.step x left (x+w) t v e α γ a₁
  target : Outlet C₁ N W.reg j g W.step r (x+w) t γ w₁
  starts : age j left (x+w)=a₁.face.age N.s
  finishes : rem j left m (x+w)=w₁.face.age N.s
  far : x+10*W.Ys≤x+w ∧ x+w+10*W.Ys≤r

theorem moving (u : W.Harbor f good x j g ℓ r left m) (h : W.Local)
    (b : Flight C₁ N W.reg j g x z left r m W.step (cover C₀ z) .absent name assign
      (Wiring.centers S.F.N W.step x r) t v w α e γ a₁ w₁) :
    W.Movement C₁ j g x z left r m name assign t v w α e γ a₁ w₁ := by
  obtain ⟨v',ex⟩ := b.supplied
  obtain ⟨src,tgt⟩ := b.physical
  have pos := b.actual.cut.trans b.actual.measured
  have h₁ : age j left (x+w)=a₁.face.age N.s := by
    unfold age
    rw [pos,show left+j.q*a₁.face.age N.s+α-left=α+a₁.face.age N.s*j.q by
      rw [Int.mul_comm (a₁.face.age N.s)];omega,Int.add_mul_ediv_right _ _ (Int.ne_of_gt j.pos),
      Int.ediv_eq_zero_of_lt b.phase.1 b.phase.2,Int.zero_add]
  have m₁ := ex.offer.exact
  refine ⟨b,src,tgt,h₁,by unfold rem;rw [h₁];omega,?_⟩
  have a := Field.product (N:=N) (j:=j) ex.offer.start.1
  have y := Field.product (N:=N) (j:=j) (Int.le_of_lt ex.offer.finish.1)
  have t₁ := u.finish.1
  rw [←m₁,Int.mul_add] at t₁
  have := u.close;have := b.phase.1;have := b.phase.2;have := j.size
  have := h.safe;have := N.nearC;have := j.pos;have := W.wide
  omega

end Circuit
end
end GSH.Terminal

