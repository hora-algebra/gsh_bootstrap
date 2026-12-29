module

public import GSH.Mixed.LaterVisits
public import GSH.Mixed.Warm

@[expose] public section

/-!
An exact recovered short path fixes every weak pilot in scope,
even though it need not agree with the old path before its start.
-/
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


theorem Journey.warm
    (u : Journey (F.line (erase w)) (F.changed w) p.hist i j q)
    (l : Journey (F.line (erase w)) (F.changed v) p.hist i j q)
    (eq : Coupled F q w v) (ok : Almanac.permitted L w)
    (time : E.radius+1≤p.hist) (size : 22≤p.hist) : Warm E q w v := by
  have le := Nat.le_trans (Nat.le_of_lt u.lt) u.le
  refine ⟨i,⟨q,le,Nat.le_refl _,eq,?_,?_⟩,le,.inr ⟨?_,?_⟩⟩
  · intro k a b
    exact ⟨u.visit l a b,l.visit u a b⟩
  · exact fun k a b => u.compare l a b
  · rw [u.blocks]
    omega
  simpa only [Almanac.changed,Journal.cost] using u.width (F.measured _ ok) size

end
end GSH.Mixed.Cold
