module

public import GSH.Mixed.Older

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

variable {l l' r' q' i' j' : Nat}

variable {age : Age p} {letter : RightPacket p M V} {price : M → V}
    {packet item : Pay.Packet (Content p M V)} {entry : Cached p M V}
    {goal : Pay.Goal}


structure OrbitSeat (F : Almanac T R s C L (Record D₀ M V b Aux))
    (S : RegisterState α M V D₀ b Aux g.d) (t : Incidence.Program α M V D₀ b Aux g.d)
    (r : Nat) (age : Age p) (letter : RightPacket p M V) (price : M → V) : Prop where
  valid : Almanac.permitted L (S.script t)
  check : ValidV U S age letter price
  inside : r≤S.first
  issued : ∃ place, F.readPost (erase (S.script t)) r=some (place,letter)
  intact : ∀ i, r<i → ¬Paid (S.script t) i
  visits : Attend (F.changed (S.script t)) S.first
  length : block (F.changed (S.script t)) r+age.val=block (F.changed (S.script t)) S.first
  cache : S.table=Pay.Tape.cut (age.val+1) (F.newer (S.script t) S.first)
  hold : S.start.owner=some (Parent p age letter price)

theorem Phase.assigned (h : Phase J E v S w t) (all : Entire J E v)
    (a : S.start.owner=some (Parent p age letter price)) :
    ∃ r, OrbitSeat F S t r age letter price ∧ Attend (F.changed v) r ∧
      block (F.changed v) r+age.val=block (F.changed v) S.first := by
  have check := h.reached.valid_V a
  have src := all.caches h.reached h.text
  obtain ⟨lo,place,_,_,occupied₀,_⟩ := check
  obtain ⟨r,z,vr,pre,num,post,e,past⟩ := src occupied₀

  have p₀ : z=(place,letter) := Sum.inl.inj (congrArg Pay.Packet.raw e.symm)
  subst z
  have owner : Attend (F.changed (S.script t)) S.first := by
    rcases h.previous.endClass with ⟨early,_⟩|⟨_,b,_⟩
    · have := p.L.age
      rw [show r=S.first by omega] at num
      omega
    exact b
  have live := (h.present Quiet.initial (Nat.le_refl _) (Nat.le_add_right _ _)).mp owner
  have m := h.current live post pre past
  have k := m.balance r (Nat.le_refl _) pre
  refine ⟨r,⟨h.reached.valid,h.reached.valid_V a,pre,⟨place,h.word ▸ post⟩,
    h.untagged_from past,owner,by omega,?_,a⟩,vr,num⟩
  rw [initial_table h.reached m.left src (all.filled h.reached h.text) live a]
  exact m.shared (by rw [elapsed,ite_eq_left live];omega)


namespace OrbitSeat
variable (h : OrbitSeat F S t r age letter price)
include h


theorem sent : Attend (F.changed (S.script t)) r := h.issued.elim fun _ k => occupied k

theorem age_low : p.L.R≤age.val := h.check.1

theorem earlier : r<S.first := by
  have len := h.length
  have := h.age_low
  have := p.L.age
  rcases Nat.eq_or_lt_of_le h.inside with e|e
  · rw [e] at len;omega
  exact e

end OrbitSeat

end Dossier
end
end GSH.Mixed.Cold

