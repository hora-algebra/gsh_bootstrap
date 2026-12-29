module

public import GSH.Mixed.VShape
public import GSH.Mixed.Extended
public import GSH.Mixed.Superseded
public import GSH.Mixed.Surplus

@[expose] public section

/-! The value announced at a V destination is independent of the
continuation through exactly the prescribed prefix. -/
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

def vAmount
    (read : ((J.press E A phi).agenda.queries L).Reader)
    (l : Incidence.Program α M V D₀ b Aux g.d)
    (v : Journal α M (Record D₀ M V b Aux) g.d) (q : Nat) (z : V) :=
  (read.pass T (read.C.act l,z) ((prior v q).drop l.length)).2

variable (read : ((J.press E A phi).agenda.queries L).Reader)
    (test : ((J.press E A phi).agenda.queries L).Tests)
    (cover : Covered J E A) (laws : Laws T)
include test cover laws

theorem Located.vAmount_read (h : Located J E v q S w x)
    (text : erase v=l++t) (after : headAt l<q) (z : V) :
    (read.pass T (read.C.act l,z) t).2=
      S.resume J E x (rest v q) (vAmount read l v q z) := by
  have initial : l++((prior v q).drop l.length)=prior v q := by
    rw [prior,text,index_later after,List.take_append,List.take_of_length_le (by omega),List.drop_left]
  have tail : t=(prior v q).drop l.length++rest v q :=
    List.append_cancel_left (as:=l) (by rw [←List.append_assoc,initial,prior_rest,text])
  have c : seals (prior v q)=0 := (FirstGap.valid h.in_text).clear h.phase.entire.segment.2
  have s₀ : read.pass T (read.C.act l,z) ((prior v q).drop l.length)=
      (read.C.act (prior v q),vAmount read l v q z) :=
    Prod.ext ((read.control ..).trans ((read.C.run_act ..).trans (congrArg _ initial))) rfl
  rw [tail,read.pass_append,s₀,h.waiting.value_at read test cover laws c]


end Dossier
end
end GSH.Mixed.Cold

