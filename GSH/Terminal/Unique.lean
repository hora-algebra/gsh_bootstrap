module

public import GSH.Terminal.Display

@[expose] public section

/-! Identification without a fixed opposition or a rigid tag shift. -/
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
variable {y₀ a p₀ j₀ c₀ v₀ ρ κ w₀ l₀ d₀ : Int}
    {t' : S.tag} {b₀ : Bool} {Y₀ : S.tag → Prop}

variable {h' : H} {i : S.tag} {pad drop tail : Int}

variable {Ys reach : Int}

variable {B : Type} {o₀ : Survey A} {u₀ : Option (Survey A)}

variable {k' v' δ' : Int}

namespace Circuit
variable (W : Circuit L C₀ N)
    {b' : Int} {i' : S.tag}

theorem distinct (h : aligned S o₀ z)
    (f : W.survives o₀ z t u δ w) (r : W.survives o₀ z t' v δ' w₀) :
    t=t' ∧ u=v ∧ δ=δ' ∧ w=w₀ := by
  obtain ⟨rfl,rfl,rfl⟩ := Ticket.unique W.large_step f.1.ticket r.1.ticket
  refine ⟨rfl,rfl,rfl,?_⟩
  let a := W.heading o₀ δ w u
  let b := W.heading o₀ δ w₀ u
  have eq : a=b := by
    apply byContradiction
    intro diff
    have hit : Pinning.slot S.B.W.P.A (W.display (some o₀) z)
        (Pinning.key S.B.W.P.A a b) := ⟨a,b,f.2.1,r.2.1,rfl⟩
    exact Pinning.key_diff S.B.W.P.A diff ((f.2.2 _ hit).trans (r.2.2 _ hit).symm)
  have l := h.2 _ _ f.1.compare.1 r.1.compare.1 eq
  have n := h.2 _ _ r.1.compare.1 f.1.compare.1 eq.symm
  obtain ⟨i,x,y⟩ := f.1.phase
  obtain ⟨i',x',y'⟩ := r.1.phase
  cases Option.some.inj (x.symm.trans x')
  apply Mix.Period.band_unique (offset_same y y')
  have := f.1.large; have := W.spread
  unfold guess at l n
  omega

def Far (o : Survey A) (z : Int) (t : S.tag) (out : Out p M V) (w : Int) :=
  ∃ u δ t', W.survives o z t u δ w ∧ Right S (o.bare w) t' ∧ S.east t'=out

theorem far_unique (h : aligned S o₀ z) {a b : Out p M V}
    (f : W.Far o₀ z t a w) (r : W.Far o₀ z t' b w₀) :
    t=t' ∧ a=b ∧ w=w₀ := by
  obtain ⟨_,_,t₁,p,l,rfl⟩ := f
  obtain ⟨_,_,t₂,v,j,rfl⟩ := r
  obtain ⟨rfl,_,_,rfl⟩ := W.distinct h p v
  rw [l.unique j]
  exact ⟨rfl,rfl,rfl⟩

theorem far_same (f : W.Far o₀ z t (S.east t') w)
    (r : Right S (o₀.bare w) i) : S.east i=S.east t' := by
  obtain ⟨_,_,_,_,l,n⟩ := f
  rw [r.unique l,n]

end Circuit
end
end GSH.Terminal
