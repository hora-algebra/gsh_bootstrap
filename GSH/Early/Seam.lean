module

public import GSH.Early.Compressed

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


variable {entry : Docket S} {o' : Survey A}

namespace Circuit
variable (W : Circuit L C₀ N)
    {b' : Int} {i' : S.tag} {α₀ α₁ : Out p M V}
    {mark : Stamp L.Q} {χ : Block S L.Q}

/-- Only the tests which will actually be used have to be supplied.
In particular a suppressed interval needs no terminal flag. -/
structure Accuracy (o : Survey A) (j : Pitch π) (v : Int)
    (entry : Docket S) : Prop where
  count : o.q=j.q
  residue : o.span%W.early.horizon=v%W.early.horizon
  active : o.informed=true → entry.1=(W.record j v).1
  probe : o.extra=true → o.later=true → j.q≤L.Q → entry.2=(W.record j v).2

namespace Accuracy
variable {W} (R : W.Accuracy o₀ j v entry)
include R

theorem ready {s : Short L.Q o₀.q o₀.phase} :
    W.early.Tiny entry o₀ s t u δ mark χ ↔ W.Tiny (o₀.use v) s t u δ mark χ := by
  constructor
  · intro a
    have b := a.trigger
    rw [R.probe a.onset a.live (R.count ▸ s.small),record] at b
    simp only [decide_eq_true_eq] at b
    have c : N.trigger (((o₀.use v).span-W.reach)/(o₀.use v).q) t := by
      change N.trigger ((v-W.reach)/o₀.q) t
      rw [R.count];exact b
    exact ⟨a.live,a.onset,a.size,W.reduceTicket R.residue a.ticket,c,a.name,a.opened⟩
  · intro a
    have b : N.trigger ((v-W.reach)/o₀.q) t := a.trigger
    rw [R.count] at b
    refine ⟨a.live,a.onset,a.size,W.reduceTicket R.residue.symm a.ticket,?_,a.name,a.opened⟩
    rw [R.probe a.onset a.live (R.count ▸ s.small),record]
    exact decide_eq_true b

omit R in
theorem verdict {s : Short L.Q o₀.q o₀.phase} :
    W.early.verdict o₀ s z u δ mark χ α₀ ↔ W.verdict (o₀.use v) s z u δ mark χ α₀ := by
  constructor
  · rintro (ex | ⟨c,a,i,y,k⟩)
    · exact .inl ex
    · exact .inr ⟨c,a,i,⟨y.last,y.phase,y.compare,y.native,y.next,y.right⟩,k⟩
  · rintro (ex | ⟨c,a,i,y,k⟩)
    · exact .inl ex
    · exact .inr ⟨c,a,i,⟨y.last,y.phase,y.compare,y.native,y.next,y.right⟩,k⟩

theorem hit :
    W.early.NearHit entry o₀ z t α₀ w ↔ W.NearHit (o₀.use v) z t α₀ w := by
  constructor
  · rintro ⟨s,u,y,m,f,b,p,k⟩
    exact ⟨_,_,_,_,_,R.ready.mp b,verdict.mp p,k⟩
  · rintro ⟨s,u,y,m,f,b,p,k⟩
    exact ⟨_,_,_,_,_,R.ready.mpr b,verdict.mpr p,k⟩

end Accuracy
end Circuit
end
end GSH.Terminal
