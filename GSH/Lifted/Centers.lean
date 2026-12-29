module

public import GSH.Wiring.Shifted
public import GSH.Mix.Rounding

@[expose] public section

/-!
A common right count test at both kinds of period. Allow
both rounding conventions and do not restrict the smaller
periods to a narrow residue band.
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

def centers (N step x r : Int) (v : Int) :=
  ∃ u y e d, Digit N u ∧ y=x+u+e*step ∧ Near step (r-y) d ∧ v=d+e

theorem two_centers (span : S.F.N≤step) (x r : Int) :
    Mix.Small (centers S.F.N step x r) 2 := by
  have := S.F.toFrame.positive
  apply Rounding.two_centers (P:=Digit S.F.N) (by omega)
  intro i j h k
  have := h.2;have := k.1;omega

def permit (N : CountClock.Machine π I Y c)
    (R₀ : Pilot.Registry S.tag num S.F.N) (b₀ : Bool)
    (t : S.tag) (y step w : Int) :=
  ∀ d, 0<d → Near step w d → N.accept R₀.book b₀ t y d

theorem Flight.permitted
    (F : Flight C₁ N R₀ j g x z left r m step s t₀ name assign
      (centers S.F.N step x r) t u w α e h a₁ w₁) :
    permit N R₀ (decide (j.q≤L.Q)) t (w₁.face.age N.s) step (r-(x+w)) := by
  intro d _ nearest
  have eq : x+w=x+u+e*step := by rw [F.amount,Int.add_assoc]
  refine F.exempt (d+e) _ ⟨u,x+w,e,d,F.nominal,eq,nearest,rfl⟩ ?_
  have right := ((Carry.Close.refl (d+e) R₀.book.order).sub F.lift.global)
  rwa [show d+e-e=d by omega] at right

theorem Flight.checked
    (F : Flight C₁ N R₀ j g x z left r m step s t₀ name assign Δ t u w α e h a₁ w₁)
    (o : Y₀ t) (a : π.plain t=false) :
    CountClock.Machine.authorized π s t₀ Y₀ t := by
  obtain ⟨p,q⟩ := F.issued.informed C₁
  exact ⟨a,p,q,o⟩

theorem Flight.measured
    (F : Flight C₁ N R₀ j g x z left r m step s t₀ name assign Δ t u w α e h a₁ w₁) :
    x+w=left+j.q*a₁.face.age N.s+α ∧
      left+j.q*m-(x+w)=j.q*w₁.face.age N.s-α := by
  obtain ⟨_,k⟩ := F.supplied
  have sum := k.offer.exact
  have eq := F.actual.cut.trans F.actual.measured
  rw [←sum,Int.mul_add]
  exact ⟨eq,by omega⟩

end
end GSH.Wiring
