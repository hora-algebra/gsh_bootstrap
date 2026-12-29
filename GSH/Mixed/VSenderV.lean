module

public import GSH.Mixed.VProofs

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

def Supply (J : Dispatching F) (E : Ledger F)
    (S : RegisterState α M V D₀ b Aux g.d)
    (x t l t₀ : Incidence.Program α M V D₀ b Aux g.d)
    (k q m key h : Nat) (d : Bid p M V) (slot : Nat) (o : Ticket p M V) (e : Nat) :=
  ∃ name row f, VAddress F l t₀ k q m name ∧
    Prepared J E S x t (headAt l+Tape.prospect s k t₀) q name row f key h d slot o e


namespace Bill
variable (loan : Bill J E S x t key h d₀ slot o e)
include loan

theorem senderV (setup : VSetup J E read m)
    (ph : Phase J E v S w (x++t)) (text : erase (S.script (x++t))=l++t₀)
    (stamp : S.first+headAt x=q) (range : VRange F l t₀ k q)
    (threshold : vCap F (S.script (x++t)) (headAt l+Tape.prospect s k t₀)<
      (F.changed (S.script (x++t))).bound)
    (late : vCap F (S.script (x++t)) (headAt l+Tape.prospect s k t₀)<
      S.position (x++t) (x.length+h) ∨ d₀.plan.mode=Pay.Mode.terminalV)
    (eq : o.plan=.low π i goal) :
    Supply J E S x t l t₀ k q m key h d₀ slot o e := by
  obtain rfl := stamp
  obtain ⟨r,letter,rfl,piece⟩ := loan.heldV setup.op ph eq
  have after := loan.activeV eq piece threshold late
  obtain ⟨name,rank,limit,addr⟩ := range.through setup.enough text after piece.active
  let age : Age p := ⟨i+e,piece.available⟩
  let f := Parent p age letter (resend T x slot o.price)
  refine ⟨name,inkRow J E S x t key,f,addr,loan,rfl,?_,?_,?_⟩
  · simp only [f,Parent,Residual.remaining,age,piece.paid,Option.map_some,repriced,eq,reduced]
  · exact ⟨r,_,after,piece.active,rank,limit,piece.earlier,piece.paid,piece.marked⟩
  intro wait
  cases goal with
  | terminal => exact (wait (.inl (by rw [eq];rfl))).elim
  | general => exact (wait (.inr (by rw [eq];rfl))).elim
  | orbit k₁ => exact ⟨r,_,after,loan.stretch piece eq,
      fun _ => ⟨rank,i+e,piece.active,limit,Nat.le_refl _⟩⟩


end Bill

end Dossier
end
end GSH.Mixed.Cold

