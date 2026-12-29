module

public import GSH.Mixed.Geom.HorizonOffset
public import GSH.Mixed.Geom.RoleAcross
public import GSH.Mixed.Geom.RoleMatched

@[expose] public section

/-! Recovering owners of low slots just after a high visit. For
the first slot, an incoming mate may begin before the high visit.
The unbroken-pair flag decides this case. -/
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

variable {a c z : PortRef α M V D₀ b Aux g.d}


variable {q' r' j' i' : Nat} {δ : Int}
    {a' c' z' : PortRef α M V D₀ b Aux g.d}
    {m₀ m₁ : Message p}

variable {l l' : Nat}

variable {lamp : GSH.Orbit.Lamp α} {Z : D₀.E.Coarse lamp.k}
    {σ : Echo U}


namespace FirstRole
variable (e : FirstRole L t q a)
include e

theorem clean (large : 3*g.d<L) (yes : a.Alone L t) : NoSplit L t q := by
  intro z c pair late
  apply Nat.le_of_not_gt
  intro bad
  have zero := e.first _ pair.2.1 late
  have high := pair.first large e.known (Nat.lt_trans bad e.later)
  have eq := pair.2.1.same e.known (by omega) (Nat.le_antisymm high zero)
  subst c
  exact yes.1.2 ⟨z,pair⟩

theorem initial (pos : 0<L) (k : NoSplit L t q) : ¬∃ z : PortRef α M V D₀ b Aux g.d, z.Mate a L t := by
  rintro ⟨z,m⟩
  exact Nat.not_le_of_lt (m.order pos) (e.first _ m.1 (k _ _ m (Nat.le_of_lt e.later)))

end FirstRole

theorem RoleMiddle.first_alone (e : RoleMiddle L t t' j j' q q' a a')
    (large : 3*g.d<L) (k : NoSplit L t q ↔ NoSplit L t' q')
    (old : a.Alone L t) : a'.Alone L t' := by
  refine ⟨⟨e.new.known,e.new.initial (by omega) (k.mp (e.old.clean large old))⟩,?_⟩
  rintro ⟨z,pair⟩
  obtain ⟨c,other,_⟩ := e.symm.pair pair
  exact old.2 ⟨c,other⟩

namespace Horizon
variable (h : Horizon E w v q q' j j' l l' r r')
include h

theorem linked (own : a.Own c L (erase w)) (after : q<a.output) :
    ∃ a' c', a'.Own c' L (erase v) ∧ q'<a'.output ∧
      MiddleShift a a' j j' ∧ MiddleShift c c' j j' := by
  rcases h.seals with ⟨e,_,k⟩|⟨z,z',e⟩
  · obtain ⟨a',c',new,f,g,d⟩ := e.own own (Nat.le_of_lt after) k
    exact ⟨a',c',new,h.symm.strict f.seen' d,.of_moved f.moved,.of_moved g.moved⟩
  rcases e.starts own.start.1 (Nat.le_of_lt after) with rfl|⟨u,_,v₀,v₁⟩
  · rcases own with ⟨alone,rfl⟩|pair
    · exact ⟨z',z',.inl ⟨e.first_alone F.opening_size h.split alone,rfl⟩,
        e.new.later,e.shift,e.shift⟩
    obtain ⟨c',new,eq⟩ := e.pair pair
    exact ⟨z',c',.inr new,e.new.later,e.shift,.of_moved eq.moved⟩
  have later : z.output<a.output := by
    have := v₀.output
    have := e.shift.output
    omega
  obtain ⟨a',c',new,f,g⟩ := e.own F.opening_size own later
  have lt := e.new.later;have := e.shift.output;have := f.output
  exact ⟨a',c',new,by omega,.of_moved f.moved,.of_moved g.moved⟩

end Horizon
end
end GSH.Mixed.Cold

