module

public import GSH.Mixed.Traverse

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


namespace Checkpoint
variable (h : Checkpoint J E v q S w x post action)
include h


theorem transfer (op : Operating J E) (reach : Traverse F v q S₁ y l l')
    (target : OnTarget post goal) :
    S₁.admitted F (y++rest v q) y.length (.high action goal) ∧
      ∀ e, S.value J E (x++rest v q) e=
        (S₁.advance F (y++rest v q) y.length (.high action goal)).value
          J E (rest v q) (T.act e (Tape.prod T x)) := by
  cases post with
  | none =>
    obtain ⟨i,j,free⟩ := h.body
    cases goal with
    | orbit | terminal => contradiction
    | general k r =>
      refine ⟨?_,free.transfer reach.cut reach.later reach.past reach.eq reach.enough k r
        op.typed op.equipped op.weak op.size.long op.laws op.safe op.reserve⟩
      exact decide_eq_true (span_pos reach.later.new reach.advance)
  | some r =>
    obtain ⟨rfl,end₀,age,letter,price,seat,rfl⟩ := h.body
    cases goal with
    | general | terminal => contradiction
    | orbit k =>
      let d : Mandate p M V := .high ⟨S.start.past,⟨age,true,price⟩⟩ (.orbit k)
      have z : Endorsed S age price d := ⟨rfl,rfl,.inl rfl⟩
      have text : erase v=erase (S.script (rest v q)) := h.phase.word
      have late := reach.later
      rw [text] at late

      obtain ⟨ok,_,_,join⟩ := seat.joined z late reach.past (reach.prompt seat text end₀)
        (by rw [end₀];exact reach.eq) op.long
      refine ⟨ok,fun e => ?_⟩
      rw [List.nil_append,show Tape.prod T ([] : Incidence.Program α M V D₀ b Aux g.d)=T.unit from rfl,T.id]
      exact join.value op.equipped e

theorem take (op : Operating J E) (reach : Traverse F v q S₁ y l l')
    (target : OnTarget post goal)
    (paid : S₁.Due J E (y++rest v q) i y.length d₀)
    (cmd : d₀.plan=.high action goal)
    (a a' : V) (claim : levy T y a' d₀.amount=T.act a (Tape.prod T x)) :
    S₁.value J E (y++rest v q) a'=S.value J E (x++rest v q) a := by
  have ord : d₀.plan.mode≠Pay.Mode.terminalV := by
    rw [cmd];cases goal <;> simp [Mandate.mode]
  rw [paid.value,ite_eq_right ord,List.take_left,List.drop_left,claim,cmd]
  exact ((h.transfer op reach target).2 a).symm


end Checkpoint

end Dossier
end
end GSH.Mixed.Cold

