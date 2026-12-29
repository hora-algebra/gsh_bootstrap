module

public import GSH.Mixed.CleanVisit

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



theorem at_payment {W : Intervals m} (h : W.paid i) :
    ∃ j, i≤j ∧ j≤i+m ∧ W.paid j ∧ W.ready j := by
  by_cases ready : W.ready i
  · exact ⟨i,Nat.le_refl _,Nat.le_add_right _ _,h,ready⟩
  by_cases busy : ∃ a, W.wins a ∧ a.held i
  · obtain ⟨a,f,u⟩ := busy
    have k := W.on_hit f u h
    cases l : a.kind with
    | low => exact False.elim (ready (.inr ⟨a,f,k,l⟩))
    | high =>
      have := u.1
      have := k.1
      have := W.duration f
      exact ⟨a.hit,by omega,by omega,⟨a,f,rfl⟩,W.high_checkpoint f l⟩
  exact False.elim (ready (.inl busy))

theorem after_payment (fin : F.Final) (hv : Listed V)
    (h : (terms J E v fin hv).paid i)
    (room : i+duration p<count (F.changed v)) :
    ∃ j, i≤j ∧ j≤i+duration p ∧ (terms J E v fin hv).ready j ∧
      CleanVisit J E v (Turn (F.changed v) j) := by
  obtain ⟨j,u,k,a,b⟩ := at_payment h
  exact ⟨_,u,k,b,paid_clean fin hv a (Nat.lt_of_le_of_lt k room)⟩

def sweep (p : Param) (K : Nat) := stride K+2*duration p

theorem Entire.find_ready (fin : F.Final) (hv : Listed V)
    (e : Entire J E v) (old : 0<i)
    (pace : 4*(E.times.near+23)≤E.radius)
    (room : i+sweep p E.times.near<count (F.changed v)) :
    ∃ j, i≤j ∧ j≤i+sweep p E.times.near ∧ (terms J E v fin hv).ready j ∧
      CleanVisit J E v (Turn (F.changed v) j) := by
  unfold sweep at *
  by_cases pay : (terms J E v fin hv).laterPay i (i+stride E.times.near)
  · obtain ⟨j,l,r,z⟩ := pay
    obtain ⟨k,b,u,c,f⟩ := after_payment fin hv z (by omega)
    exact ⟨_,by omega,by omega,c,f⟩
  obtain ⟨j,l,r,z⟩ := e.find_clean old pace (by omega) pay
  by_cases busy : ∃ a, Won J E v a ∧ a.held j
  · obtain ⟨a,w,k⟩ := busy
    have := w.short
    unfold Award.held at k
    obtain ⟨t,x,y,u,q⟩ := after_payment fin hv (J:=J) (E:=E) (v:=v)
      (i:=a.hit) ⟨a,w,rfl⟩ (by omega)
    exact ⟨_,by omega,by omega,u,q⟩
  exact ⟨j,l,by omega,.inl busy,z⟩


end Dossier
end
end GSH.Mixed.Cold

