module

public import GSH.Mixed.VColumn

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


/-- Only a successful order is imported. Its dedicated
unconditional row excludes every new intervening payment. -/
def vHistory (recent : Recent p) (row : Row p) : Replacement p :=
  ⟨fun _ => none,some row,none,recent⟩

@[simp] theorem vHistory_designated :
    designated (vHistory recent row)=some (row,capacity p) := rfl

def vMark (src : Beacon.Past p) (q : Nat) := (Archive.localField q src).row

theorem vMark.stored (U : Beacon.Tables p) (src : Beacon.Past p) (q q' : Nat) :
    RowsAt U ((q':Int)-q) src (Beacon.Past.stored
      ((vMark src q).shift (-(q':Int)))) := by
  change U.channel.table.store 0 src.row=U.channel.table.store ((q':Int)-q)
    ((vMark src q).shift (-(q':Int))).reveal
  rw [Row.shifted U.channel,Forecast.Table.store_twice]
  simp only [vMark,Archive.localField,Row.reveal,Position.shifted U.channel,Archive.base U.channel,
    Forecast.Table.store,Forecast.Table.shift_twice,Int.zero_add]
  rw [show (q:Int)+(-q'+(q'-q))=0 by omega]
  rfl


end Dossier
end
end GSH.Mixed.Cold

