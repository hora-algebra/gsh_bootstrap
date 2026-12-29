module

public import GSH.Mixed.Hazard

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


theorem Arrived.no_gap (fin : F.Final) (hv : Listed V)
    (h : Arrived J E S t) (a : Arrived J E S₁ t')
    (e : erase S.past++t=erase S₁.past++t')
    (order : S.first≤S₁.first) (late : S₁.first<S.position t q)
    (u : S.Quiet J E t q) : S=S₁ ∧ t=t' := by
  have le : headAt (erase S.past)≤headAt (erase S₁.past) := by
    rw [erase_head,erase_head];exact order
  have f : (erase S.past).length≤(erase S₁.past).length := by
    have l := index_mono (t:=erase S.past++t) le
    rw [h.canonical.index_eq,e,a.canonical.index_eq] at l
    exact l
  let x := (erase S₁.past).drop (erase S.past).length
  have z : erase S.past++x=erase S₁.past := by
    have k := congrArg (List.take (erase S.past).length) e
    rw [List.take_left,List.take_append_of_le_length f] at k
    unfold x
    conv => lhs;lhs;rw [k]
    rw [List.take_append_drop]
  have b : t=x++t' := List.append_cancel_left (by rw [←List.append_assoc,z,e])

  subst t
  have l : x.length<q := by
    have k := congrArg headAt z
    rw [head_advance,erase_head,erase_head] at k
    apply Nat.lt_of_not_ge
    intro r
    have z := gap.ordered (x++t') r
    rw [gap.split] at z
    unfold position point first at late
    omega
  have eq : Waiting J E (erase S₁.past) t' S x := ⟨z,h,u.down l⟩
  obtain ⟨rfl,_⟩ := eq.same fin hv (.blank a)
  exact ⟨rfl,List.append_cancel_left e⟩

end Dossier
end
end GSH.Mixed.Cold

