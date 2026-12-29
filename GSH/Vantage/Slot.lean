module

public import GSH.Vantage.Mode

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

/-- A finite right-side observation. Both functions only need to
be specified in the delayed grid's local window. -/
def booth (S : Station K G) (bare : Int → Int) (extended : Int → Prop) (t : S.tag) (y : Int) :=
  S.F.R t y ∧ ∃ i η, nearby S i ∧ 0≤η ∧ η≤1 ∧
    y=bare i+i+G.D*η ∧ (η=1 → S.F.tail t=true ∧ extended i)

theorem table {bare : Int → Int} {extended : Int → Prop}
    (h : ∀ i, nearby S i → bare i=raw S screen (c₀+i))
    (e : ∀ i, nearby S i → (extended i ↔ (screen (c₀+i)).extra=1)) :
    booth S bare extended t y ↔ Receiver S screen c₀ t y := by
  constructor
  · rintro ⟨u,i,η,m,b,n,q,v⟩
    rw [h i m,raw] at q
    refine ⟨u,c₀+i,η,by rw [show c₀+i-c₀=i by omega];exact m,b,n,by omega,?_⟩
    intro flag
    exact ⟨(v flag).1,(e i m).mp (v flag).2⟩
  · rintro ⟨u,i,η,m,b,n,q,v⟩
    have sum : c₀+(i-c₀)=i := by omega
    refine ⟨u,i-c₀,η,m,b,n,?_,?_⟩
    · rw [h _ m,raw,sum];omega
    · intro flag
      exact ⟨(v flag).1,(e _ m).mpr (by rw [sum];exact (v flag).2)⟩

theorem canonical (S : Station K G) (g₀ : Valid S.F.N span screen) (x : Int) :
    Digit S.F.N (piece S screen x) := by
  have guard : G.D≤S.F.N := by
    apply Int.le_of_dvd g₀.pos
    change G.D∣S.B.F.N
    rw [S.B.total];exact Int.dvd_mul_right ..
  have b := g₀.bounds x;have d := G.pos
  unfold piece distance mode top
  split <;> exact ⟨by omega,by omega⟩

theorem finalPosition (S : Station K G) (m : mode S.F.N screen x=1) :
    piece S screen x=G.D-1 := by
  unfold piece distance
  rw [m,Int.one_mul]
  unfold mode at m;split at m <;> omega

end Circuit
end
end GSH.Terminal
