module

public import GSH.Forecast.Scope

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

theorem earlier (proposal : Guards.Proposal W.reg.book W.reg.m k t u)
    (count : r-(x+z+W.reach)=k*W.step+δ) (strict : e<k)
    (range : -(300*W.Ys)≤δ ∧ δ≤300*W.Ys) :
    Ahead W.reg W.step r c₀ k e t u opt ∧ W.step<2*(r-c₀) ∧
      -(500*W.Ys)≤r-c₀-(k-e)*W.step ∧ r-c₀-(k-e)*W.step≤500*W.Ys := by
  have v := Rounding.relative_lift (t:=k) (S:=W.step) (r:=r) (j:=x+z+W.reach)
    (by omega) scope.nominal (scope.room (Int.le_refl _)) strict
  refine ⟨⟨proposal,scope.origin,strict,v.1.near⟩,v.2.1,?_⟩
  have := v.2.2;have := W.wide;have := W.size;omega

theorem matchWarning (h : Ahead W.reg W.step r c₀ k e t u opt)
    (count : r-(x+z+W.reach)=k*W.step+δ) (next : some t≠opt)
    (side : points C₀ π o₁ t w) (ok : hitNear S o₀ z (W.guess δ w u))
    (same : ∀ a, center S z a →
      o₀.head a = trace (a+z-v))
    (test : W.inspect o₁ (r-c₀) trace t') :
    ¬S.B.marked (o₀.head (W.guess δ w u)) t'.1 := by
  have dist := prox ok scope.rate
  have nominal := scope.start
  obtain ⟨decode,eq⟩ := (Guards.relative_decode W.reg.book W.reg.m u
    h.report scope.origin).resolve_left (fun e => next e.1)
  let b := w-(k-e)*W.step-(k-e)%W.reg.m t
  have loaded : W.unwrap o₁ (k-e) b := ⟨_,_,_,decode,side,rfl⟩
  have cmp : r-c₀+b=W.guess δ w u+z-v := by
    rw [show b=w-(k-e)*W.step-u by rw [←eq],Int.sub_mul]
    unfold guess;omega
  rw [same _ ok.1,←cmp]
  exact test _ _ (Int.sub_pos_of_lt h.strict) h.near loaded (cmp.symm ▸ dist)

theorem warned (h : Ahead W.reg W.step r c₀ k e t u opt)
    (count : r-(x+z+W.reach)=k*W.step+δ) (next : some t≠opt)
    (side : points C₀ π o₁ t w) (ok : hitNear S o₀ z (W.guess δ w u))
    (same : ∀ a, center S z a →
      o₀.head a = trace (a+z-v))
    (test : W.inspect o₁ (r-c₀) trace t')
    (left : S.F.L i v) (right : S.F.R t' y)
    (near : Physical.Near S.F.N G.D v y z) :
    i=t' :=
  S.B.veto left right near ok.2 (scope.matchWarning h count next side ok same test)

end Scope
end Circuit
end
end GSH.Terminal
