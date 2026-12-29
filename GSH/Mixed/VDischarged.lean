module

public import GSH.Mixed.VBacking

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

theorem kept (S : RegisterState α M V D₀ b Aux g.d)
    (F : Almanac T R s C L (Record D₀ M V b Aux))
    (t : Incidence.Program α M V D₀ b Aux g.d) (j : Nat)
    (local₀ : ¬z₀.aim.general) :
    (S.advance F t j z₀).script (t.drop j)=S.script t := by
  simp only [script,advance,Mandate.entered,ite_eq_right local₀,attach,
    List.append_assoc,←plain_add,List.take_append_drop]


namespace Bill
variable (loan : Bill J E S x t key h d₀ slot o e)
include loan

theorem long (op : Operating J E)
    (due : f.remaining=some (repriced T x slot o e))
    (delayed : ¬o.plan.aim.general)
    (flow : VFlow F S x S₁ t i j)
    (owner : S₁.start.owner=some f)
    (row : designated S₁.start.past=some (inkRow J E S x t key,capacity p))
    (hold : Collateral F S (x++t) (x.length+h) r m d₀.plan)
    (edge : Brink F (S.script (x++t)) (S₁.script t) i j r r')
    (good : Adequate F S₁ t r') :
    ∀ z, S.resume J E x t z=S₁.value J E t z := by
  have sent := loan.resend_as op due
  apply sent.closes op flow owner row
  · rw [aperture,←sent.plan.same]
    exact hold.counted flow edge good
  intro _
  have old : ¬d₀.plan.aim.general := loan.plan.symm ▸ delayed
  have new := show ¬(repriced T x slot o e).plan.aim.general from
    (by rw [←sent.plan.general];exact old)
  obtain ⟨k,k',rear⟩ := hold.path.warm (E:=E) edge
    (Collateral.project (h:=h) flow edge) (Nat.le_trans op.long hold.lower)
  dsimp only [Adjourn]
  rw [advance_first,advance_first,kept _ _ _ _ new]
  have prev := kept S F (x++t) (x.length+h) old
  rw [←List.drop_drop,List.drop_left] at prev
  rw [prev]
  exact ⟨_,_,_,_,rear⟩


end Bill

end Dossier
end
end GSH.Mixed.Cold

