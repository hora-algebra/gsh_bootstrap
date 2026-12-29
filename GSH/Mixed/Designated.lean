module

public import GSH.Mixed.Newer

@[expose] public section

/-!
An explicit remaining high appointment or a low appointment
obtained from an actual ordinal. No receipt can name an
arbitrary low action for a recalled ordinal.
-/
set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Geom.Tape Avoider GSH.Recall
open scoped Classical
noncomputable section
variable {α β M D V : Type} {d L : Nat} {g : RawScale} {s : GSH.Sites.Scale}

open GSH.Mixed.PacketSpec
open GSH.Pay (Goal Owner Order Limits Offer Receipt)
open GSH.Stages (listed_inj listed_pi)
variable {p : Param} {x : Int}

def designated (h : Replacement p) : Option (Row p × Nat) :=
  match h.designated with
  | none => h.dedicated.map (fun r => (r,capacity p))
  | some k => (h.rows k).bind fun f =>
    if f.always then some (f.row,capacity p-(k.1.val+1)) else none

theorem designated_active {h : Replacement p} {r : Row p} {t : Nat}
    (e : designated h=some (r,t)) :
    ∃ a f, retained h a f ∧ f.row=r ∧ f.always ∧ t+a=capacity p := by
  unfold designated at e
  split at e
  · obtain ⟨x,g,u⟩ := Option.map_eq_some_iff.mp e
    cases u
    exact ⟨0,⟨r,true⟩,.inr ⟨rfl,rfl,g⟩,rfl,rfl,rfl⟩
  next k _ =>
    obtain ⟨f,a,u⟩ := Option.bind_eq_some_iff.mp e
    split at u
    · next yes =>
      have hi := k.1.isLt
      cases u
      exact ⟨_,_,.inl ⟨k,a,rfl⟩,rfl,yes,by omega⟩
    contradiction

abbrev Residual (p : Param) (M V : Type) :=
  Explicit p M V ⊕ (Age p × RightPacket p M V × (M → V))

namespace Residual

def remaining : Residual p M V → Option (Ticket p M V)
  | .inl h => some ⟨.high h.action h.target.goal,h.b⟩
  | .inr (age,v,b) =>
      ((v.plan.goal).adjust p.L age).map fun target =>
        ⟨.low v.plan age target,b⟩

def allowance (p : Param) (age : Nat) : Goal → Nat
  | .orbit n => n
  | .general n _ => n+p.L.H
  | .terminal => p.L.d-age

def duration : Residual p M V → Nat
  | .inl h => allowance p 0 h.target.goal
  | .inr (age,v,_) =>
    match (v.plan.goal).adjust p.L age with
    | some g => allowance p age g
    | none => 0

theorem listed (p : Param) (hm : Listed M) (hv : Listed V) :
    Listed (Residual p M V) :=
  sum_listed (explicit p hm hv) ((Listed.fin _).prod
    ((rightPacket p hm hv).prod (listed_pi hm (fun _ => hv))))

end Residual

structure Start (p : Param) (M V : Type) where
  past : Replacement p
  owner : Option (Residual p M V)

namespace Start
variable (u : Start p M V)

def ticket := u.owner.bind Residual.remaining

def held (r : Int) : Message.Old p :=
  u.owner.bind fun _ => (designated u.past).map fun row =>
    (Beacon.Past.stored (row.1.shift (-r)),row.2)

def first (p : Param) (M V : Type) : Start p M V :=
  ⟨Dispatch.emptyHistory p,none⟩

theorem listed (p : Param) (hm : Listed M) (hv : Listed V) :
    Listed (Start p M V) := by
  apply listed_inj ((replacement p).prod (Residual.listed p hm hv).opt)
    (fun h => (h.past,h.owner))
  rintro ⟨_,_⟩ ⟨_,_⟩
  simp

end Start
end
end GSH.Mixed.Cold
