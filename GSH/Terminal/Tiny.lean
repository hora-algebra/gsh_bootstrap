module

public import GSH.Terminal.Turns

@[expose] public section

/-!
The small-period candidate. A foreign match uses only a
projection, without any guessed seam. In the native case
one possible gap in the last cycle determines the right name.
-/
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

variable {h' : H} {i : S.tag} {pad drop tail : Int}

variable {Ys reach : Int}

variable {B : Type} {o₀ : Survey A} {u₀ : Option (Survey A)}

variable {k' v' δ' : Int}

abbrev Block (S : Station K G) (Q : Int) :=
  GuardScale.Binding.Field S.B (Necklaces.Name Q A) (Stamp Q) (Out p M V)

def own (C : Equipment S D Q) (t : S.tag) :=
  C.guard.key S.B t.1

theorem own_positive (C : Equipment S D Q) (h : (S.F.info t).1=.positive) :
    (own C t).lamp=(C.params t).lamp ∧ (own C t).index=none := by
  have hit : S.B.typeOf t.1=.positive := h
  have b : t.1.1≠Scaled.inner K.n := fun e => by cases hit.symm.trans ((S.B.is_inner _).mp e)
  rw [own,GuardScale.Binding.key,dite_eq_right b,hit]
  exact ⟨rfl,rfl⟩

namespace Circuit
variable (W : Circuit L C₀ N)
    {χ₀ χ₁ : Block S L.Q} {mark mark' : Stamp L.Q} {i' : S.tag}

def jump (o : Survey A) (δ : Int) := o.east (-δ)-o.head W.reach

def probe (o : Survey A) (z δ : Int) (χ₀ : Block S L.Q) :=
  C₀.guard.seen S.B z (W.jump o δ) χ₀

structure Tiny (o : Survey A) (s : Short L.Q o.q o.phase) (t : S.tag)
    (u δ : Int) (mark : Stamp L.Q) (χ₀ : Block S L.Q) : Prop where
  live : o.later=true
  onset : o.extra=true
  size : o.q≤π.d
  ticket : Ticket W.reg W.step W.reach (300*W.Ys) o.span t u δ
  trigger : N.trigger ((o.span-W.reach)/o.q) t
  name : (own C₀ t).atPhase s.typeOf mark
  opened : C₀.guard.West S.B t u χ₀

structure AtEnd (o : Survey A) (s : Short L.Q o.q o.phase)
    (z u δ : Int) (mark : Stamp L.Q) (w : Int) (i : S.tag) : Prop where
  last : 0≤ -w ∧ -w<o.q
  phase : s.phase w=mark
  compare : hitNear S o z (W.guess δ w u)
  native : (own C₀ i).native s.typeOf
  next : ¬(own C₀ i).atPhase s.typeOf mark
  right : Right S (o.bare w) i

def verdict (o : Survey A) (s : Short L.Q o.q o.phase)
    (z u δ : Int) (mark : Stamp L.Q) (χ₀ : Block S L.Q) (out : Out p M V) :=
  GuardBook.Foreign C₀.board.toScale s.typeOf (W.probe o z δ χ₀) out ∨
    GuardBook.Native C₀.board.toScale s.typeOf mark (W.probe o z δ χ₀) ∧
      ∃ w t, W.AtEnd o s z u δ mark w t ∧ S.east t=out

def NearHit (o : Survey A) (z : Int) (t : S.tag) (out : Out p M V) (y : Int) :=
  ∃ s u δ mark χ₀, W.Tiny o s t u δ mark χ₀ ∧
    W.verdict o s z u δ mark χ₀ out ∧ y= -δ

theorem tiny_unique {s : Short L.Q o₀.q o₀.phase}
    (a : W.Tiny o₀ s t u δ mark χ₀) (b : W.Tiny o₀ s t' v δ' mark' χ₁) :
    t=t' ∧ u=v ∧ δ=δ' ∧ mark=mark' ∧ χ₀=χ₁ := by
  obtain ⟨rfl,rfl,rfl⟩ := Ticket.unique W.small_step a.ticket b.ticket
  have ord := a.ticket.1.2
  have r : (own C₀ t).lamp=some (s.typeOf,mark) := a.name
  have f : (own C₀ t).lamp=some (s.typeOf,mark') := b.name
  exact ⟨rfl,rfl,rfl,(Prod.mk.inj (Option.some.inj (r.symm.trans f))).2,
    a.opened.exact b.opened (by rw [ord];simp)⟩

theorem end_unique {s : Short L.Q o₀.q o₀.phase}
    (a : W.AtEnd o₀ s z u δ mark w t) (b : W.AtEnd o₀ s z u δ mark w₀ t') :
    w=w₀ ∧ t=t' := by
  have eq := s.detect (a.phase.trans b.phase.symm)
  have k := Period.band_unique eq (by have := a.last;have := b.last;omega)
  subst w₀
  exact ⟨rfl,a.right.unique b.right⟩

end Circuit
end
end GSH.Terminal
