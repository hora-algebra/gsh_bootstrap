module

public import GSH.Forecast.Shields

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


theorem guard_near (C₀ : Equipment S D L.Q)
    (near : Physical.Near S.F.N G.D v y z) :
    GuardBook.Near S.F.N (v+y) z (300*(C₀.guard.W S.B).stride) := by
  have base : G.D≤(C₀.guard.W S.B).stride := by
    change G.D ≤ G.D*G.Φ
    simpa only [Int.mul_one] using
      Int.mul_le_mul_of_nonneg_left (show 1≤G.Φ by have := G.fp;omega) (Int.le_of_lt G.pos)
  have pos := (C₀.guard.W S.B).pos
  obtain ⟨i,b,l,u,x,e,rfl⟩ := near
  have m := Int.mul_le_mul_of_nonneg_left l (Int.le_of_lt G.pos)
  have n := Int.mul_le_mul_of_nonneg_left u (Int.le_of_lt G.pos)
  rw [Int.mul_neg,Int.mul_one] at m;rw [Int.mul_one] at n
  let f := v+y+(G.D*i+b)
  have h := Int.emod_add_mul_ediv f S.F.N
  refine ⟨-(f/S.F.N),?_⟩
  rw [Int.neg_mul,Int.mul_comm (f/S.F.N)]
  dsimp only [f] at *
  omega


namespace Scope
variable {W} (scope : W.Scope (j:=j) o₀ x z r c₀ v e opt)
include scope

variable {s : Short L.Q o₀.q o₀.phase} {mark : Stamp L.Q} {χ : Block S L.Q}

theorem arbitration
    (b : W.Tiny o₀ s t u δ mark χ)
    (ans : W.verdict o₀ s z u δ mark χ α₀)
    (past : Ahead W.reg W.step r c₀ k e t u opt)
    (count : r-(x+z+W.reach)=k*W.step+δ)
    (classify : some t=opt → (S.F.info i).1=.positive ∧
      t=i ∧ s.phase (c₀-r)=mark)
    (prior : (S.F.info i).1≠.outer)
    (left : S.F.L i v) (right : S.F.R t' y)
    (near : Physical.Near S.F.N G.D v y z)
    (zeta : Int → Int)
    (test : W.inspect o₀ (r-c₀) zeta t')
    (honest : ∀ a, center S z a → o₀.head a = zeta (a+z-v))
    (guard : W.shield zeta (r-c₀) y t' s (c₀-r))
    (difference : GuardBook.Near S.F.N
      (W.jump o₀ δ) (W.delta zeta y (k-e))
      (300*(C₀.guard.W S.B).stride)) :
    i=t' := by
  obtain ⟨l,hl⟩ := C₀.guard.west_exists S.B left
  obtain ⟨q,hq⟩ := C₀.guard.east_exists S.B right
  obtain ⟨_,_,tight⟩ := scope.earlier past.report count past.strict
    ⟨b.ticket.2.1,b.ticket.2.2.1⟩
  obtain ⟨f,p⟩ := guard.2.2 q (by rw [Int.sub_zero];exact hq) _
    ⟨k-e,⟨Int.sub_pos_of_lt past.strict,past.near,tight⟩,rfl⟩
  have next := b.ticket.1.2
  rcases ans with ex | ⟨native,_,_,a,_⟩
  · exact C₀.guard.conflict b.opened next (show (own C₀ t).native s.typeOf from
      ⟨mark,b.name⟩) left right prior hl hq guard.1 f (guard_near C₀ near) difference ex
  by_cases toe : some t=opt
  · obtain ⟨tag,rfl,eq⟩ := classify toe
    rw [eq] at p
    exact False.elim (C₀.guard.phase_conflict b.opened next b.name tag b.name hl hq p
      (guard_near C₀ near) difference native)
  · exact scope.warned past count toe (.inr ⟨s,a.last.1,a.last.2,a.phase.symm ▸ b.name⟩)
      a.compare honest test left right near

end Scope
end Circuit
end
end GSH.Terminal
