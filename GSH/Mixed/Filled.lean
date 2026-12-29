module

public import GSH.Mixed.FreeValue

@[expose] public section

/-!
Access can remove an old suffix of the age tape. It cannot
remove a younger entry while preserving an older one.
-/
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




variable {packet item : Pay.Packet (Content p M V)}

def Filled (F : Almanac T R s C L (Record D₀ M V b Aux))
    (v : Journal α M (Record D₀ M V b Aux) g.d)
    (S : RegisterState α M V D₀ b Aux g.d) :=
  ∀ ⦃m packet⦄, S.table m=some packet →
    ∀ ⦃k item⦄, k≤m → Origin F v S.first k item → S.table k=some item

theorem keep_lower {X : Type} {p : Pay.Tape X} {child : Option (Pay.Owner X)}
    {v u : Pay.Packet X} (a : carry p child m=some v)
    (le : k≤m) (entry : p k=some u) : carry p child k=some u := by
  cases child with
  | none =>
    rw [carry,Pay.Tape.cut,ite_eq_left (Nat.lt_of_le_of_lt le (after_cut a).1)]
    exact entry
  | some c =>
    cases c with
    | h => exact entry
    | v =>
      rw [carry,Pay.Tape.cut,ite_eq_left (Nat.lt_of_le_of_lt le (after_cut a).1)]
      exact entry

namespace Phase
variable (h : Phase J E v S w t) (a : S.Due J E t i j d₀)
    (o : d₀.plan.mode≠Pay.Mode.terminalV)
include h a o

theorem younger (l : k<S.span F t j)
    (origin : Origin F v (S.position t j) k item) : S.uncut F t j k=some item := by
  obtain ⟨r,z,u,b,num,post,rfl,_⟩ := origin
  have e := h.span_edge a o
  have d : S.first≤r := Nat.le_of_not_gt fun f => by
    have x : block (F.changed v) r≤block (F.changed v) S.first :=
      Line.label_mono _ (Nat.le_of_lt f)
    omega
  have v₀ : AtAge (F.changed (S.script t)) r (S.position t j) k := by
    rcases Nat.eq_or_lt_of_le b with rfl|lt
    · exact .inl ⟨rfl,by omega⟩
    have p := (h.prior_site a o d lt).mpr u
    exact .inr ⟨lt,p,Nat.add_left_cancel ((h.prior_age a o p d lt).trans num.symm)⟩
  rw [uncut,Pay.Tape.advance,ite_eq_left l,Almanac.newer_visit a.1.valid b v₀ (by omega),←h.word,post]
  rfl

theorem retained (l : k≤m)
    (r : S.uncut F t j m=some packet)
    (size : m<p.L.d) (hold : S.span F t j≤k) (full : Filled F v S)
    (origin : Origin F v (S.position t j) k item) : S.uncut F t j k=some item := by
  rw [uncut,Pay.Tape.advance,ite_eq_right (Nat.not_lt.mpr (Nat.le_trans hold l))] at r
  rw [uncut,Pay.Tape.advance,ite_eq_right (Nat.not_lt.mpr hold)]
  refine full r (Nat.sub_le_sub_right l _) ?_
  obtain ⟨u,z,time,low,num,post,rfl,fresh⟩ := origin
  have e := h.span_edge a o
  have ended : S.first≤S.position t j := (bounds _ _ _).1

  have previous : u≤S.first := by
    apply Nat.le_of_not_gt
    intro bad
    have l₀ := AtAge.strict bad time low
    unfold elapsed at l₀
    omega
  have room : block (F.changed v) S.first≤block (F.changed v) (S.position t j) :=
    Line.label_mono _ ended
  exact ⟨u,z,time,previous,by omega,post,rfl,fun a h k => fresh a h (Nat.le_trans k ended)⟩

theorem keeps (full : Filled F v S) : Filled F v (S.advance F t j d₀.plan) := by
  intro m packet e k item l g
  have right := from_cache e
  have size := (registered right).2
  obtain ⟨pos,r⟩ := after_cut right
  rw [installed_table] at e ⊢
  apply keep_lower e l
  rw [aperture,Pay.Tape.cut,ite_eq_left (Nat.lt_of_le_of_lt l pos)]
  rw [advance_first] at g
  rcases Nat.lt_or_ge k (S.span F t j) with lt|ge
  · exact h.younger a o lt g
  exact h.retained a o l r size ge full g

end Phase

theorem Entire.filled (h : Entire J E v) (y : Arrived J E S t)
    (e : erase v=erase S.past++t) : Filled F v S := by
  induction y with
  | start =>
    intro m p₀ noted
    rw [table,Register.reveal] at noted
    split at noted <;> contradiction
  | paid y k o ih =>
    rw [advance_erase,List.append_assoc,List.take_append_drop] at e
    obtain ⟨_,a⟩ := h.entered y e
    exact a.keeps k o (ih e)


end Dossier
end
end GSH.Mixed.Cold

