module

public import GSH.Mixed.Surplus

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

theorem Due.resumed (h : S.Due J E (x++y) i j d₀)
    (laws : Laws T) (l : x.length≤j) (z : V) :
    S.resume J E x y z=
      if d₀.plan.mode=Pay.Mode.terminalV then levy T (y.take (j-x.length)) z d₀.amount
      else (S.advance F (x++y) j d₀.plan).value J E ((x++y).drop j)
        (levy T (y.take (j-x.length)) z d₀.amount) := by
  rw [Dossier.resume,h.value]
  have p : levy T ((x++y).take j) T.zero d₀.amount=d₀.amount := by
    rw [levy,laws.onto.transport,laws.comm,T.origin]
  split
  · next a =>
    rw [p,(h.1.end_eq a).1,List.length_append,Nat.add_sub_cancel_left,List.take_length]
    rfl
  rw [p,levy,value_shift J E laws,T.action,List.drop_append,List.drop_eq_nil_of_le l,List.nil_append,
    ←Tape.prod_append laws,List.take_append_drop]

theorem unpaid (h : S.Quiet J E (x++y) ((x++y).length+1))
    (laws : Laws T) (z : V) :
    S.resume J E x y z=levy T y z (J.balance S.past (x++y)) := by
  rw [resume,free_value h,levy,laws.onto.transport,laws.comm T.zero,T.origin]
  rfl


end Dossier
end
end GSH.Mixed.Cold

