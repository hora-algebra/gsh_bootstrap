module

public import GSH.Mixed.Currency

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

variable {a c z : PortRef α M V D₀ b Aux g.d}


variable {q' r' j' i' : Nat} {δ : Int}
    {a' c' z' : PortRef α M V D₀ b Aux g.d}
    {m₀ m₁ : Message p}

structure Entries (F : Almanac T R s C L (Record D₀ M V b Aux))
    (w v : Journal α M (Record D₀ M V b Aux) g.d)
    (r r' : Nat) : Prop where
  first : Almanac.permitted L w
  second : Almanac.permitted L v
  attend : ∀ i, Attend (F.changed w) (r+i) ↔ Attend (F.changed v) (r'+i)
  spent : ∀ i j, elapsed (F.changed w) (r+i) (r+j) = elapsed (F.changed v) (r'+i) (r'+j)
  post : ∀ i, F.readPost (erase v) (r'+i) =
    (F.readPost (erase w) (r+i)).map (Transport.post ((r':Int)-r))

theorem AtAge.after {P : Line} (k : AtAge P i j m) (before : r≤j)
    (room : m<elapsed P r j) : r≤i := by
  apply Nat.le_of_not_gt
  intro bad
  have lo : block P i≤block P r := P.label_mono (Nat.le_of_lt bad)
  rcases k with ⟨g,_⟩|⟨_,_,z⟩
  · omega
  unfold elapsed at room z
  omega

namespace Entries
variable (h : Entries F w v r r')
include h

theorem amount (j : Nat) :
    elapsed (F.changed w) r (r+j)=elapsed (F.changed v) r' (r'+j) := by
  simpa using h.spent 0 j

theorem age (i j k : Nat) :
    AtAge (F.changed w) (r+i) (r+j) k ↔ AtAge (F.changed v) (r'+i) (r'+j) k := by
  simp only [AtAge,h.spent,h.attend,Nat.add_left_cancel_iff,Nat.add_lt_add_iff_left]

theorem paid (old : AtAge (F.changed w) (r+i) (r+j) m) (le : i≤j) (bound : m<p.L.d) :
    F.newer v (r'+j) m=(F.newer w (r+j) m).map (Transport.item ((r':Int)-r)) := by
  rw [Almanac.newer_visit h.first (Nat.add_le_add_left le _) old bound,
    Almanac.newer_visit h.second (Nat.add_le_add_left le _) ((h.age ..).mp old) bound,h.post]
  cases F.readPost (erase w) (r+i) <;> rfl

theorem internal (room : m<elapsed (F.changed w) r (r+j)) :
    F.newer v (r'+j) m=(F.newer w (r+j) m).map (Transport.item ((r':Int)-r)) := by
  by_cases u : ∃ i, i≤j ∧ m<p.L.d ∧ AtAge (F.changed w) (r+i) (r+j) m
  · obtain ⟨i,l,b,e⟩ := u
    exact h.paid e l b
  have a : F.newer w (r+j) m=none := by
    cases k : F.newer w (r+j) m with
    | none => rfl
    | some x =>
      obtain ⟨i,_,_,l,e,c,_⟩ := Almanac.witnessed k
      obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le (c.after (Nat.le_add_right ..) room)
      exact False.elim (u ⟨z,by omega,l,c⟩)
  rw [a,Option.map_none]
  cases k : F.newer v (r'+j) m with
  | none => rfl
  | some x =>
    rw [h.amount] at room
    obtain ⟨i,_,_,l,e,c,_⟩ := Almanac.witnessed k
    obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le (c.after (Nat.le_add_right ..) room)
    exact False.elim (u ⟨z,by omega,l,(h.age ..).mpr c⟩)

end Entries
end
end GSH.Mixed.Cold
