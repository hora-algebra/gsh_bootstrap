module

public import GSH.Mixed.VColumn
public import GSH.Mixed.VRelay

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


/-- The two histories have a common suffix from the observer
and align on default visits there. Demands do not refer to the
earlier motion before this occurrence. -/
structure VFlow (F : Almanac T R s C L (Record D₀ M V b Aux))
    (S : RegisterState α M V D₀ b Aux g.d)
    (x : Incidence.Program α M V D₀ b Aux g.d)
    (S₁ : RegisterState α M V D₀ b Aux g.d)
    (t : Incidence.Program α M V D₀ b Aux g.d) (i j : Nat) : Prop where
  cut : Canonical x
  rel : Parted F (S.script (x++t)) (S₁.script t) i j (S.first+headAt x) S₁.first

namespace VFlow
variable (flow : VFlow F S x S₁ t i j)
include flow


omit flow in
theorem pos (m : Nat) : S.position (x++t) (x.length+m)+S₁.first=
    S₁.position t m+(S.first+headAt x) := by
  rw [position,position,point,point,gap.after]
  unfold first
  omega

theorem canonical (k : Nat) :
    FirstGap (x++t) (x.length+k) ↔ FirstGap t k := by
  simp only [FirstGap,List.length_append,Nat.add_le_add_iff_left,List.take_append,
    List.take_of_length_le (Nat.le_add_right x.length k),Nat.add_sub_cancel_left,flow.cut.add]

theorem clock (E : Ledger F) (k : Nat) :
    E.beat S.past (x++t) (x.length+k) + E.beat S₁.past t 0 =
      E.beat S₁.past t k + E.beat S.past (x++t) x.length := by
  rw [beat_read E flow.rel.ok,beat_read E flow.rel.ok,beat_read E flow.rel.valid,beat_read E flow.rel.valid]
  simp only [position,point,gap.split,gap.after,show gap t 0=0 from rfl,Nat.add_zero,←Nat.add_assoc]
  exact flow.rel.routes.offset _ 0

theorem signs (ok : Equipped J E) (k : Nat)
    (visible : ((S₁.sample J E t).notice (k+1)).present) :
    let P := S.sample J E (x++t)
    let Q := S₁.sample J E t
    (P.notice (x.length+(k+1))).present ∧ P.kind (x.length+(k+1))=Q.kind (k+1) ∧
      ColumnsAt U ((S₁.first:Int)-(S.first+headAt x:Nat))
        (P.notice (x.length+(k+1))).column (Q.notice (k+1)).column := by
  have u := Archive.heard visible
  have z := (flow.canonical k).mpr u
  rw [Archive.query u] at visible
  dsimp only
  rw [←Nat.add_assoc,Archive.query u,Archive.query z,future_fresh u,future_fresh z]
  have on : (E.announce (S.script (x++t))
      (S.position (x++t) (x.length+k))).present :=
    (flow.rel.symm.relayColumn ok (bounds ..).1 (pos k).symm visible).1
  have news := flow.rel.relayColumn ok (i:=S.position (x++t) (x.length+k))
    (by rw [position,point,gap.after];unfold first;omega) (pos k) on
  exact ⟨on,news.2⟩

end VFlow


end Dossier
end
end GSH.Mixed.Cold

