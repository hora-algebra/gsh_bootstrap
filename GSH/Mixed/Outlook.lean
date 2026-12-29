module

public import GSH.Mixed.NoEarlierWeak

@[expose] public section

/-!
A transfer preserving admissions of every later fresh candidate.
The before predicate includes the compulsory comparison rows
of unsuccessful and expired openings when they still apply.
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

variable {a c z : PortRef α M V D₀ b Aux g.d}
    {o : Ticket p M V} {d₁ : Bid p M V}


structure Outlook (E : Ledger F)
    (S : RegisterState α M V D₀ b Aux g.d)
    (x : Incidence.Program α M V D₀ b Aux g.d)
    (S₁ : RegisterState α M V D₀ b Aux g.d)
    (t : Incidence.Program α M V D₀ b Aux g.d) : Prop extends Passage F S x S₁ t where
  typed : Archive.Typed E
  pilot : Calibrated E
  warm : Warm E S₁.first (S.script (x++t)) (S₁.script t)
  clean : Clear E S (x++t) (block (F.changed (S.script (x++t))) S₁.first)
  tests : ∀ i, S₁.first≤i → ∀ m,
    Archive.allows E S.start.past (S.script (x++t)) S.first i m ↔
    Archive.allows E S₁.start.past (S.script (x++t)) S₁.first i m

theorem Passage.captured (h : Passage F S x S₁ t)
    (typed : Archive.Typed E) (pilot : Calibrated E)
    (warm : Warm E S₁.first (S.script (x++t)) (S₁.script t))
    (clean : Clear E S (x++t) (block (F.changed (S.script (x++t))) S₁.first))
    (copy : Archive.Captured E S.start.past (S.script (x++t)) S.first S₁.first S₁.start.past) :
    Outlook E S x S₁ t :=

  ⟨h,typed,pilot,warm,clean,fun _ l m => (copy.test h.after l m).symm⟩

theorem Passage.direct (h : Passage F S [] S₁ t)
    (typed : Archive.Typed E) (pilot : Calibrated E)
    (warm : Warm E S₁.first (S.script t) (S₁.script t))
    (same : S₁.start.past=S.start.past) :
    Outlook E S [] S₁ t := by
  have eq : S₁.first=S.first := h.base
  refine ⟨h,typed,pilot,warm,?_,?_⟩
  · rintro _ ⟨_,_,_,a,_,l,_⟩
    rw [eq] at l
    exact Nat.not_le_of_lt l ((F.changed _).label_mono a)
  intro _ _ _
  rw [eq,same]


namespace Outlook
variable (h : Outlook E S x S₁ t)
include h


theorem compare (J : Dispatching F) (first : FirstGap t i) :
    Archive.accepted J E S (x++t) (x.length+i) ↔ Archive.accepted J E S₁ t i := by
  have a : S₁.first≤S₁.position t i := (bounds _ _ _).1
  rw [Archive.prior h.typed h.ok ((h.canonical i).mpr first),
    Archive.prior h.typed h.valid first,h.messages h.warm h.pilot,h.pos,h.tests _ a,
    h.pair.shift_allows (Nat.le_refl _) a]

theorem board (J : Dispatching F) :
    (S.sample J E (x++t)).Match (S₁.sample J E t) x.length :=
  h.records h.warm h.pilot J

end Outlook

end Dossier
end
end GSH.Mixed.Cold

