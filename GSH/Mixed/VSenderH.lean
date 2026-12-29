module

public import GSH.Mixed.VSenderV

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


namespace Bill
variable (loan : Bill J E S x t key h d₀ slot o e)
include loan

theorem senderH (setup : VSetup J E read m)
    (ph : Phase J E v S w (x++t)) (text : erase (S.script (x++t))=l++t₀)
    (stamp : S.first+headAt x=q) (range : VRange F l t₀ k q)
    (late : vCap F (S.script (x++t)) (headAt l+Tape.prospect s k t₀)<
      S.position (x++t) (x.length+h) ∨ d₀.plan.mode=Pay.Mode.terminalV)
    (eq : o.plan=.high action goal) :
    Supply J E S x t l t₀ k q m key h d₀ slot o e := by
  obtain rfl := stamp
  obtain ⟨orig,stamp⟩ := Applied_packed loan.drawn _ _ eq
  have payment := (loan.ticket setup.op.safe).1
  have isH := loan.classified setup.op ph
  rw [eq] at payment isH
  obtain ⟨aim,z,checked⟩ := payment.explicit orig stamp.symm
  let row := inkRow J E S x t key
  let f : Residual p M V := .inl ⟨row,aim,action,resend T x slot o.price⟩
  have goods : f.remaining=some (repriced T x slot o e) := by
    rw [repriced,eq,Residual.remaining];dsimp only; rw [z];rfl
  have valid (u : VName p) : CanIssue F (S.script (x++t))
      (headAt l+Tape.prospect s k t₀) (S.first+headAt x) u row f :=
    ⟨rfl,isH,checked⟩
  obtain ⟨base,_,plain⟩ := range.general setup.ranks setup.enough
  by_cases stop : RegularEnd o.plan
  · exact ⟨base,row,f,plain,loan,rfl,goods,valid base,fun e => (e stop).elim⟩
  have strict := late.resolve_right (fun e => stop (.inl (loan.plan ▸ e)))
  cases goal with
  | terminal => exact (show False from (by have u := loan.moves.2.1;rw [eq] at u;exact u)).elim
  | general => exact (stop (.inr (by rw [eq];rfl))).elim
  | orbit n₀ =>
    obtain ⟨r,hold⟩ := loan.heldH ph eq
    have earlier := hold.path.after hold.upper strict
    by_cases lo : r≤S.first+headAt x
    · have lt := (loan.after (fun a => stop (.inl (loan.plan ▸ a)))).1
      rw [position,cut] at lt
      obtain ⟨n,way,_⟩ := hold.path.through lo (Nat.le_of_lt lt) loan.preamble
      obtain ⟨u,rank,limit,addr⟩ := range.through setup.enough text earlier way
      exact ⟨u,row,f,addr,loan,rfl,goods,valid u,fun _ => ⟨r,_,earlier,hold,fun _ =>
        ⟨rank,n,way,limit,True.intro⟩⟩⟩
    exact ⟨base,row,f,plain,loan,rfl,goods,valid base,fun _ =>
      ⟨r,_,earlier,hold,fun hit => (lo hit).elim⟩⟩


end Bill

end Dossier
end
end GSH.Mixed.Cold

