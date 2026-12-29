module

public import GSH.Mixed.NoChange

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

variable {packet : Pay.Packet (Content p M V)} {live : 0<count (F.changed v)}
    {history : Nat → Nat → Option Nat}


variable {age : Age p} {letter : RightPacket p M V} {price : M → V}
    {explicit : Explicit p M V} {bank : Pay.Tape (Content p M V)}
    {hit : Int} {child : Pay.Owner (Content p M V)}


variable {i' j' : Nat}
    {w' : Journal α M (Record D₀ M V b Aux) g.d} {d₁ : Bid p M V}


variable {r₁ r₂ : Award}


variable {fin : F.Final} {hv : Listed V}
  {s₀ : GSH.Control.Scales} {Θ η : Nat}
open GSH.Dispatch GSH.Opportunity


def CleanVisit (J : Dispatching F) (E : Ledger F)
    (v : Journal α M (Record D₀ M V b Aux) g.d) (q : Nat) :=
  ∀ S w x, Located J E v q S w x →
    Clear E S (x++rest v q) (E.beat S.past (x++rest v q) x.length)

theorem Entire.find_clean
    (e : Entire J E v) (old : 0<i)
    (pace : 4*(E.times.near+23)≤E.radius)
    (room : i+stride E.times.near<count (F.changed v))
    (no : ¬(terms J E v fin hv).laterPay i (i+stride E.times.near)) :
    ∃ j, i≤j ∧ j≤i+stride E.times.near ∧ CleanVisit J E v (Turn (F.changed v) j) := by
  have lo := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) room
  obtain ⟨S,w,x,h⟩ := e.locate (Journal.live.mp lo)
  let qi := Turn (F.changed v) i
  let t := x++rest v qi
  let b := E.beat S.past t x.length
  obtain ⟨r,low,up,z⟩ := clear_window E h.phase.reached.valid pace b
  let j := i+(r-b)
  have left : i≤j := Nat.le_add_right _ _
  have right : j≤i+stride E.times.near := by unfold stride j;omega
  refine ⟨j,left,right,?_⟩

  intro R u y l
  have t₀ := turn_block lo
  have t₁ := turn_block (Nat.lt_of_le_of_lt right room)
  obtain ⟨rfl,k⟩ := h.concurrent (fin:=fin) (hv:=hv) l t₀ t₁ old left
    (fun ⟨a,b,c,d⟩ => no ⟨a,b,Nat.le_trans c right,d⟩)
  have z' : b+j=E.beat S.past (y++rest v _) y.length+i :=
    h.advance_clock l t₀ t₁ k
  rw [show E.beat S.past (y++rest v (Turn (F.changed v) j)) y.length=r from by
    unfold j at *;omega,←k]
  exact z

theorem paid_clean (fin : F.Final) (hv : Listed V)
    (hit : (terms J E v fin hv).paid i)
    (room : i<count (F.changed v)) :
    CleanVisit J E v (Turn (F.changed v) i) := by
  intro S w x h
  have yes : Attend (F.changed v) (Turn (F.changed v) i) := attend_iff.mpr ⟨i,room,rfl⟩
  exact h.incoming (h.paid_site yes (turn_block room) hit)

end Dossier
end
end GSH.Mixed.Cold

