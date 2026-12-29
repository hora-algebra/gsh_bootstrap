module

public import GSH.Mixed.OfferedSeat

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


def lead (p : Param) (δ : Nat) := 1002*δ+100*(p.hist*δ)+100*(p.L.d*δ)

def OnTarget (post : Option Nat) (goal : Pay.Goal) : Prop :=
  match post,goal with
  | some _, .orbit _ | none, .general .. => True
  | _,_ => False

structure Traverse (F : Almanac T R s C L (Record D₀ M V b Aux))
    (v : Journal α M (Record D₀ M V b Aux) g.d) (q : Nat)
    (S₁ : RegisterState α M V D₀ b Aux g.d)
    (y : Incidence.Program α M V D₀ b Aux g.d) (l l' : Nat) : Prop where
  cut : Canonical y
  later : Late F (erase v) (erase (S₁.script (y++rest v q))) l l'
  past : S₁.first≤l'
  eq : q+l'=S₁.first+headAt y+l
  far : (F.line (erase v)).clock s.δ l + lead p s.δ ≤
    (F.line (erase v)).clock s.δ q

namespace Traverse
variable (h : Traverse F v q S₁ y l l')
include h

theorem enough : (F.line (erase v)).clock s.δ l + 1002*s.δ+100*(p.hist*s.δ) ≤
    (F.line (erase v)).clock s.δ q := by
  have := h.far;unfold lead at *;omega

theorem advance : S₁.first<S₁.position (y++rest v q) y.length := by
  have z := (F.measured _ h.later.old).pos
  have a := h.later.deep (i:=q) (by have := h.enough;omega)
  rw [position,Journal.cut]
  have pos := h.past
  have e := h.eq
  unfold first at e pos ⊢
  omega

theorem prompt (seat : OrbitSeat F S (rest v q) r age letter price)
    (text : erase v=erase (S.script (rest v q))) (end₀ : S.first=q) :
    l+2*s.δ<r := by
  have b := seat.raw
  have upper := (F.measured _ seat.valid).interval_high (show
    r<(F.line (erase (S.script (rest v q)))).bound from seat.sent.1)
    (n:=age.val)
  rw [b,Nat.min_eq_left (Nat.le_of_lt (show S.first<
    (F.line (erase (S.script (rest v q)))).bound from seat.visits.1)),end₀,←text] at upper
  have z := (F.measured _ h.later.old).pos
  have a : age.val*s.δ≤p.L.d*s.δ := Nat.mul_le_mul_right _ (Nat.le_of_lt age.isLt)
  have f := h.far
  unfold lead at f
  have := h.later.deep (i:=r) (by omega)
  omega

end Traverse

end Dossier
end
end GSH.Mixed.Cold

