module

public import GSH.Mixed.PaidAgain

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

variable {action : HAction p M V} {post : Option Nat}
    {live : 0<count (F.changed v)} {history : Nat → Nat → Option Nat}

variable {y' z' : Incidence.Program α M V D₀ b Aux g.d}
    {w' : Journal α M (Record D₀ M V b Aux) g.d}
    {N r₁ r₂ : Nat}

theorem past_cut (e : SamePast t t' q) :
    t.take (index t q)=t'.take (index t' q) := by
  obtain ⟨a,l,r,rfl,rfl,b⟩ := e
  rw [index_first b,index_first b,List.take_append_of_le_length (index_le _ _),
    List.take_append_of_le_length (index_le _ _)]

theorem local_cut (same : SamePast (erase (S.script t)) (erase (S.script t')) q)
    (b : FirstGap t j) (deep : S.first<S.position t j) (early : S.position t j≤q) :
    t.take j=t'.take j ∧ j≤t'.length := by
  have join := same.shorter early
  rw [script,script,attach,attach,erase_add,erase_add,returns,returns] at join
  have a := past_cut join
  have d : headAt (erase S.past)<S.position t j := by rw [erase_head];exact deep
  have loc : S.position t j-headAt (erase S.past)=gap t j := by
    rw [erase_head,position,point,Nat.add_sub_cancel_left]

  rw [index_later d,index_later d,loc,b.eq,List.take_append,List.take_append,
    List.take_of_length_le (Nat.le_add_right _ _),List.take_of_length_le (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left,Nat.add_sub_cancel_left] at a
  have c := List.append_cancel_left a
  have f := congrArg List.length c
  rw [List.length_take,List.length_take,Nat.min_eq_left b.1,
    Nat.min_eq_left (index_le _ _)] at f
  rw [←f] at c
  exact ⟨c,by have := index_le t' (gap t j);omega⟩

end Dossier
end
end GSH.Mixed.Cold

