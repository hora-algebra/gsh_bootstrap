module

public import GSH.Forecast.Earlier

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

namespace Scope
variable {W} (scope : W.Scope (j:=j) o₀ x z r c₀ v e opt)
include scope

theorem broad (f : W.Far o₀ z t α₀ w) (below : e=0 ∨ 10*W.Ys≤r-c₀) :
    L.Q<j.q ∧ ∃ k u δ, Ahead W.reg W.step r c₀ k e t u opt ∧
      r-(x+z+W.reach)=k*W.step+δ ∧ W.step<2*(r-c₀) ∧
      points C₀ π o₀ t w ∧ hitNear S o₀ z (W.guess δ w u) := by
  obtain ⟨u,δ,_,b,_⟩ := f
  have hd := b.1.ticket
  have sm := W.size
  have wide := W.wide
  have lo := hd.2.1;have high := hd.2.2.1
  obtain ⟨k,p,eq,pos,weak⟩ := scope.present hd (by omega)
  have strict : e<k := by
    by_cases ne : e=k
    · subst e
      have := scope.nominal;omega
    · omega
  obtain ⟨h,s,_⟩ := scope.earlier p eq strict (by omega)
  exact ⟨scope.reading.1 ▸ b.1.large,k,u,δ,h,eq,s,.inl ⟨b.1.large,b.1.position⟩,
    b.1.compare⟩

theorem broad_unshifted (f : W.Far o₀ z t α₀ w)
    (unshifted : opt=none)
    (same : ∀ a, center S z a → o₀.head a = trace (a+z-v))
    (test : W.inspect o₀ (r-c₀) trace t')
    (left : S.F.L i v) (right : S.F.R t' y)
    (near : Physical.Near S.F.N G.D v y z) :
    i=t' := by
  have origin := scope.origin
  rw [unshifted] at origin
  obtain ⟨_,_,_,_,h,g,_,a,b⟩ := scope.broad f (.inl origin)
  exact scope.warned h g (by simp [unshifted]) a b same test left right near

theorem broad_positive (f : W.Far o₀ z t α₀ w)
    (below : e=0 ∨ 10*W.Ys≤r-c₀)
    (right : permit N W.reg false t' y W.step (r-c₀)) :
    some t'=opt := by
  obtain ⟨_,_,_,_,h,_⟩ := scope.broad f below
  exact h.large right

end Scope
end Circuit
end
end GSH.Terminal
