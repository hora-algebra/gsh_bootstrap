module

public import GSH.Arrivals.Actual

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

namespace Actual
variable {W} (a : W.Actual C₁ o₀ j g x z left r c₀ t u e α h a₁)
include a

theorem size : o₀.q≤π.d := by rw [a.time.1];exact j.size

theorem delta (short : 0≤z ∧ z<S.F.N) (low : 0≤W.reach ∧ W.reach≤π.d)
    (leftbound : -2*π.d≤c₀-r) (stop : c₀≤r) :
    -(4*π.d)≤W.error x z r e ∧ W.error x z r e≤4*π.d := by
  have := a.shift.actual.cut
  have high := W.high
  have b : 0<u ∧ 1000*u<S.F.N := S.B.leftShort a.visible.1.1
  unfold error
  omega

theorem selected_color (large : L.Q<j.q) :
    ∃ d, C₀.offset t=some d ∧ d.val=α ∧ L.allowed o₀.q o₀.phase (c₀-r) α := by
  rcases a.checked with ⟨s,_,_⟩ | ⟨_,_,d,f⟩
  · have := s.small;have := a.time.1;omega
  · exact ⟨d,f⟩

theorem survives (large : L.Q<j.q)
    (short : 0≤z ∧ z<S.F.N) (low : 0≤W.reach ∧ W.reach≤π.d)
    (hit : cuts L o₀ π.d (c₀-r)) :
    W.survives o₀ z t u (W.error x z r e) (c₀-r) := by
  obtain ⟨k,gap,eq,use⟩ := a.selected_color large
  have l := hit.1;have n := hit.2.1
  have showUp : W.Listed o₀ z t u (W.error x z r e) (c₀-r) :=
    ⟨a.live,by rw [a.time.1];exact large,a.size,a.mark (a.delta short low (by omega) (by omega)),
      hit,⟨k,gap,by rw [eq];exact use⟩,a.score⟩
  exact W.survives_true showUp a.at_origin a.anchor.1

theorem far (large : L.Q<j.q)
    (short : 0≤z ∧ z<S.F.N) (low : 0≤W.reach ∧ W.reach≤π.d)
    (hit : cuts L o₀ π.d (c₀-r)) (heard : Right S (o₀.bare (c₀-r)) t') :
    W.Far o₀ z t (S.east t') (c₀-r) :=
  ⟨_,_,_,a.survives large short low hit,heard,rfl⟩

theorem finalCuts (large : L.Q<j.q) (stop : c₀≤r) (short : r-c₀<j.q+L.Q) :
    cuts L o₀ π.d (c₀-r) := by
  obtain ⟨_,_,_,use⟩ := a.selected_color large
  exact brief use (by rw [a.time.1];exact large) a.size (by omega) (by have := a.time.1;omega)

end Actual
end Circuit
end
end GSH.Terminal
