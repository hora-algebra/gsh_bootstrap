module

public import GSH.Mixed.Designated

@[expose] public section

/-!
The installation check uses the supplied designation and
all immediate tests. The state returned at payment is a
function of the actual acquisition, including failed or
unavailable ordinals.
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

namespace Mandate
variable (m : Mandate p M V)

def installation : Mandate p M V → Option (Install p M V)
  | .high a _ => some (.inl a.post)
  | .low b _ _ => b.request

def order : Order (Content p M V) :=
  match m.installation with
  | none => .skip
  | some (.inl r) => if r.install then .recallV r.age else .skip
  | some (.inr e) => .issueH (Hot.Register.emit Content.target (.inr e))

def propose (atHit : Int) : Owner (Content p M V) → Option (Residual p M V × Row p)
  | .h raw =>
    match raw.raw with
    | .inl _ => none
    | .inr h =>
      if h.row.isH ∧ raw.target=h.target.goal then some (.inl h,h.row) else none
  | .v raw age goal =>
    match m.installation,raw.raw with
    | some (.inl r),.inl (atPost,v) =>
      if age=r.age.val ∧ r.install ∧ raw.target=v.plan.goal ∧
          v.plan.goal.adjust p.L age=some goal then
        some (.inr (r.age,v,r.b),⟨v.forecast,atPost.shift atHit⟩)
      else none
    | _,_ => none

def allowed (atHit : Int) (child : Owner (Content p M V)) :=
  ∃ action row life, m.propose atHit child=some (action,row) ∧
    designated m.history=some (row,life) ∧ action.duration≤life

def admit (atHit : Int) (child : Owner (Content p M V)) :=
  decide (m.allowed atHit child)

def next (atHit : Int) (child : Option (Owner (Content p M V))) : Start p M V :=
  ⟨m.history,child.bind fun c => (m.propose atHit c).map Prod.fst⟩

def command (atHit : Int) : Receipt (Content p M V) (Start p M V) :=
  ⟨m.mode,m.order,m.admit atHit,m.next atHit⟩

@[simp] theorem next_history (atHit : Int) (child : Option (Owner (Content p M V))) :
    (m.next atHit child).past=m.history := rfl

@[simp] theorem next_empty (atHit : Int) : (m.next atHit none).owner=none := rfl

variable {m} {child : Owner (Content p M V)}
    {cache : Pay.Tape (Content p M V)}

theorem installed (h : (m.command x).install p.L cache=some child) :
    m.mode.permit m.order ∧ m.order.prepare p.L cache=some child ∧ m.allowed x child := by
  unfold Pay.Receipt.install command at h
  dsimp only at h
  split at h
  · next permitted =>
    split at h
    · next y ok =>
      split at h
      · next done =>
        cases h
        exact ⟨permitted,ok,of_decide_eq_true done⟩
      contradiction
    contradiction
  contradiction

theorem installed_data (h : (m.command x).install p.L cache=some child) :
    ∃ action row life, m.propose x child=some (action,row) ∧
      (m.next x (some child)).owner=some action ∧
      designated m.history=some (row,life) ∧ action.duration≤life := by
  obtain ⟨a,r,n,h,e,t⟩ := (installed h).2.2
  exact ⟨a,r,n,h,by simp [next,h],e,t⟩

end Mandate
end
end GSH.Mixed.Cold
