module

public import GSH.Forecast.Broad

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

variable {s : Short L.Q o₀.q o₀.phase} {mark : Stamp L.Q} {χ : Block S L.Q}

theorem native_separation (veto : W.AtEnd o₀ s z u δ mark w i)
    (eq : r-(x+z+W.reach)=e*W.step+δ) (nom : v=u) :
    r-c₀<10*W.Ys := by
  have p := diameter veto.compare.1 (centered S z)
  have rate := scope.start
  have band := veto.last
  have size : o₀.q≤π.d := by rw [scope.reading.1];exact j.size
  have h := W.high;have y := W.wide;have := W.size
  unfold guess at p;omega

theorem coupled (b : W.Tiny o₀ s t u δ mark χ)
    (zero : S.F.R i y)
    (actual : Guards.Lift W.reg.book W.reg.m e t' v)
    (eq : r-(x+z+W.reach)=e*W.step+δ)
    (native : (own C₀ i).native s.typeOf)
    (switches : GuardBook.Near S.F.N (v+y)
      (z+W.jump o₀ δ) (300*(C₀.guard.W S.B).stride))
    (ans : W.verdict o₀ s z u δ mark χ α₀)
    (twin : Guards.Proposal W.reg.book W.reg.m e t u) :
    r-c₀<10*W.Ys := by
  have tags : t=t' := Option.some.inj (W.reg.book.injective (i:=some t')
    (twin.global.symm.trans actual.global))
  subst t'
  have len : v=u := actual.localRead.symm.trans twin.localRead
  rcases ans with ex | ⟨_,_,_,end_,_⟩
  · obtain ⟨l,a⟩ := C₀.guard.east_exists S.B zero
    rw [len] at switches
    exact False.elim (C₀.guard.deep_native b.opened a native switches ex)
  · exact scope.native_separation end_ eq len

theorem prior (b : W.Tiny o₀ s t u δ mark χ)
    (single : r-(x+z+W.reach)=e*W.step+δ → e=0 ∨
      Guards.Lift W.reg.book W.reg.m e t' v ∧ 10*W.Ys≤r-c₀ ∧
      ∃ i y, S.F.R i y ∧ (own C₀ i).native s.typeOf ∧
        GuardBook.Near S.F.N (v+y) (z+W.jump o₀ δ)
          (300*(C₀.guard.W S.B).stride))
    (ans : W.verdict o₀ s z u δ mark χ α₀) :
    ∃ k, Ahead W.reg W.step r c₀ k e t u opt ∧
      r-(x+z+W.reach)=k*W.step+δ ∧ W.step<2*(r-c₀) ∧
      -(500*W.Ys)≤r-c₀-(k-e)*W.step ∧ r-c₀-(k-e)*W.step≤500*W.Ys := by
  obtain ⟨k,p,eq,pos,weak⟩ := scope.present b.ticket (Int.le_refl _)
  have strict : e<k := by
    by_cases ne : e=k
    · subst k
      rcases single eq with e0 | ⟨guard,dist,i,y,h,n,e⟩
      · omega
      · exact False.elim (Int.not_lt_of_ge dist (scope.coupled b h guard eq n e ans p))
    · omega
  obtain ⟨h,v⟩ := scope.earlier p eq strict ⟨b.ticket.2.1,b.ticket.2.2.1⟩
  exact ⟨_,h,eq,v⟩

end Scope
end Circuit
end
end GSH.Terminal
