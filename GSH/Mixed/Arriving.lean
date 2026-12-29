module

public import GSH.Mixed.Receiving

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


theorem direct_on {P : Line} {A₀ : Path P} {z : HName p}
    {δ : Nat} (e : Dispatch.directs A₀ δ q r post z) :
    OnTarget (post.map A₀.time) z.goal := by
  cases post with
  | none =>
    have k : z.rank.isSome=true := e.2
    rw [HName.goal]
    cases v : z.rank with
    | none => rw [v] at k;contradiction
    | some => trivial
  | some r =>
    have k : z.rank=none := e.2.1
    rw [HName.goal,k]
    trivial

structure Arriving (F : Almanac T R s C L (Record D₀ M V b Aux))
    (v : Journal α M (Record D₀ M V b Aux) g.d) (q : Nat)
    (S₁ : RegisterState α M V D₀ b Aux g.d)
    (t : Incidence.Program α M V D₀ b Aux g.d) (j l l' : Nat) : Prop where
  cut : FirstGap t j
  later : Late F (erase v) (erase (S₁.script t)) l l'
  past : S₁.first≤l'
  eq : q+l'=S₁.position t j+l
  far : (F.line (erase v)).clock s.δ l + lead p s.δ ≤
    (F.line (erase v)).clock s.δ q

namespace Arriving
variable (h : Arriving F v q S₁ t j l l')
include h

theorem late : l<q := by
  have z := (F.measured _ h.later.old).pos
  have r := h.later.deep (i:=q) (by have e := h.far;unfold lead at e;omega)
  omega

theorem tail : t.drop j=rest v q := by
  have e := h.eq
  have g := h.late
  have p := h.past
  have a : (erase (S₁.script t)).drop (index (erase (S₁.script t)) (S₁.position t j))=
      rest v q := by
    generalize eu : erase v=u at *
    generalize eb : erase (S₁.script t)=b₀ at *
    rw [rest,eu]
    have a := h.later
    rw [eu,eb] at a
    obtain ⟨a,b,c,rfl,rfl,rfl,rfl,_⟩ := a
    rw [index_later g,index_later (by omega),←List.drop_drop,List.drop_left,
      ←List.drop_drop,List.drop_left]
    simp only [show S₁.position t j-headAt b=q-headAt a by omega]
  have u : S₁.first<S₁.position t j := by omega
  rw [script,attach,erase_add,returns,index_later (by rw [erase_head];exact u),
    ←List.drop_drop,List.drop_left,erase_head,
    position,point,Nat.add_sub_cancel_left,(gap.index_gap _ h.cut.1).mpr h.cut.2] at a
  exact a

theorem traveled : Traverse F v q S₁ (t.take j) l l' := by
  refine ⟨h.cut.2,?_,h.past,h.eq,h.far⟩
  rw [←h.tail,List.take_append_drop]
  exact h.later

end Arriving

end Dossier
end
end GSH.Mixed.Cold

