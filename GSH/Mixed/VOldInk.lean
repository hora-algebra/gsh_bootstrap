module

public import GSH.Mixed.VIdentify

@[expose] public section

set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Geom.Tape Avoider GSH.Recall
open scoped Classical
noncomputable section
variable {α β M D V : Type} {d L : Nat} {g : RawScale} {s : GSH.Sites.Scale}

open GSH.Incidence GSH.Mixed.PacketSpec
variable {p : Param} {U : GSH.Beacon.Tables p} {n b : Nat}
  {D₀ : GSH.Beacon.Ports U n} {Aux : Type}
  {T : Action α M V} {R : Raw α g} {C : Code α M}
  {F : Almanac T R s C L (Record D₀ M V b Aux)}
  {w v : Journal α M (Record D₀ M V b Aux) g.d}
  {i j k q r m : Nat}

open Journal Hot
variable {t t' x y : Incidence.Program α M V D₀ b Aux g.d}

variable {J : Dispatching F} {E : Ledger F} {A : AuditCap α M (Record D₀ M V b Aux) g.d}
    {u : Start p M V} {d₀ : Bid p M V}
variable {B : Stored p M V} {r₀ : Claim p M V A}
    {X : Type} {phi : AnswerKey p M V A → Incidence.Program α M V D₀ b Aux g.d →
      Incidence.Program α M V D₀ b Aux g.d → X}

variable {S S₁ S₂ : RegisterState α M V D₀ b Aux g.d} {z₀ : Mandate p M V}

namespace Dossier

variable {a c z : PortRef α M V D₀ b Aux g.d}
    {o : Ticket p M V} {d₁ : Bid p M V}

variable {l left right t₀ x₀ y₀ u₀ : Incidence.Program α M V D₀ b Aux g.d}
    {name : VName p} {π : LowPlan p M V}
    {z₀' z₁ z₂ : V} {age : Age p} {letter : RightPacket p M V}
    {price : M → V} {slot₀ slot₁ i₀ j₀ q₀ q₁ k₀ h : Nat}
    {post : Option Nat} {action : HAction p M V}
    {read : ((J.press E A phi).agenda.queries L).Reader}

variable {v' w' : Journal α M (Record D₀ M V b Aux) g.d}
    {cap j' l' m' r' q' a₀ l₀ : Nat}
variable {slot : Nat} {explicit : Explicit p M V} {Δ : Int} {goal : Pay.Goal}
    {recent : Recent p} {m₀ m₁ : Message p} {«recall» : PacketSpec.Recall p M V}
    {row : Row p} {src : Beacon.Past p} {f : Residual p M V}
    {packet : Pay.Packet (Content p M V)}
    {key key' dest key₀ N : Nat}

variable {e : Nat}

variable {place : Position p} {r₁ : Nat}


theorem Phase.coded
    (ph : Phase J E v S w t)
    (hold : S.start.owner=some (Parent p age letter price)) :
    ∃ r place life, OrbitSeat F S t r age letter price ∧
      F.readPost (erase (S.script t)) r=some (place,letter) ∧
      designated S.start.past=some
        (⟨letter.forecast,place.shift ((S.first:Int)%U.total)⟩,life) := by
  obtain ⟨r,seat,ar,age₁⟩ := ph.assigned ph.entire hold
  obtain ⟨lo,x,life,_,covered,_,code,_⟩ := seat.check
  obtain ⟨j,z,aj,le,age₂,visible,eq,_⟩ := ph.entire.caches ph.reached ph.text covered
  have id : z=(x,letter) := Sum.inl.inj (congrArg Pay.Packet.raw eq.symm)
  subst z
  have pos := p.L.age
  have first : j<S.first := Nat.lt_of_le_of_ne le (by intro z;rw [z] at age₂;omega)
  have now := (ph.present Quiet.initial (Nat.le_refl _) (Nat.le_add_right _ _)).mp seat.visits
  have same : j=r := AtAge.unique (j:=S.first) (m:=age.val)
    (.inr ⟨first,aj,by rw [elapsed,ite_eq_left now];omega⟩)
    (.inr ⟨seat.earlier,ar,by rw [elapsed,ite_eq_left now];omega⟩)
  subst j
  exact ⟨_,_,_,seat,ph.word ▸ visible,code⟩

theorem Phase.identify
    (ph : Phase J E v S w t)
    (ticket : S.start.ticket=some o) (q : Nat) :
    Identified F (S.script t) 0 S.first q
      (vMark ((S.sample J E t).notice 0).row q) o.plan := by
  obtain ⟨f,hold,remaining⟩ := Option.bind_eq_some_iff.mp ticket
  cases f with
  | inl h =>
    obtain ⟨_,high,life,code,_⟩ := ph.reached.valid_H hold
    cases remaining
    rw [stored_ink hold code]
    exact high
  | inr age =>
    obtain ⟨age,letter,price⟩ := age
    obtain ⟨goal,adjust,rfl⟩ := Option.map_eq_some_iff.mp remaining
    obtain ⟨r,z,life,seat,visible,code⟩ := ph.coded hold
    rw [stored_ink hold code]
    exact ⟨r,z,letter,visible,seat.intact,seat.raw,fun _ => seat.age_low,rfl,
      .inr adjust,cache_sign U z S.first q letter⟩

end Dossier
end
end GSH.Mixed.Cold

