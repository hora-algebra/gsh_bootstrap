module

public import GSH.Mixed.RewriteRead

@[expose] public section

/-!
Choose a specimenesentative of a finite summary of the earlier
script. Any requested regular fields may be included without
altering the construction. The only compulsory field here
is the syntax of a segment on all continuations.
-/
set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Geom.Tape Avoider GSH.Recall
open scoped Classical
noncomputable section
variable {α β M D V : Type} {d L : Nat} {g : RawScale} {s : GSH.Sites.Scale}

open GSH.Mixed.PacketSpec
variable {T : Action α M V} {R : Raw α g} {C : Code α M}
    {F : Almanac T R s C L D} {q i j k r m n δ : Nat}
    {t u : Tape α M D g.d} {w v : Journal α M D g.d}
    {p : Param} {P Q : Line} {a : Rank p}
    {good : Tape α M D d → Prop} {Y : Tape α M D d → Line}

open Journal

namespace Capsule
variable {A : Type} (Q : Capsule A)

def specimen (v : Q.State) : List A :=
  if h : ∃ w, Q.read w=v then h.choose else []

@[simp] theorem read_specimen (w : List A) : Q.read (Q.specimen (Q.read w))=Q.read w := by
  have k : ∃ u, Q.read u=Q.read w := ⟨w,rfl⟩
  rw [specimen,dite_eq_left k]
  exact k.choose_spec

end Capsule

abbrev AuditCap (α M D : Type) (d : Nat) := Capsule (Symbol (α×Bool) M D d)

namespace Almanac
variable (F : Almanac T R s C L D)

def Supports (_ : Almanac T R s C L D) (A : AuditCap α M D g.d) :=
  ∀ ⦃w v⦄, A.read w=A.read v → ∀ x, (permitted L (attach w x) ↔ permitted L (attach v x))

theorem supports (A : AuditCap α M D g.d) :
    ∃ B : AuditCap α M D g.d, F.Supports B ∧ ∀ ⦃w v⦄, B.read w=B.read v → A.View w v := by
  obtain ⟨Q,r⟩ := F.recorded.regular
  refine ⟨Q.capture.pair A.capture,?_,?_⟩
  · intro w v k x
    simp only [Capsule.pair_read,Capsule.capture_read] at k
    have e : Q.View w v := (Prod.mk.inj k).1
    exact iff_of_eq (e.answer r (plain x))
  intro w v k
  simp only [Capsule.pair_read,Capsule.capture_read] at k
  exact (Prod.mk.inj k).2

variable {F} {A : AuditCap α M D g.d}

theorem Supports.fits (e : F.Supports A) (w : Journal α M D g.d) (x : Tape α M D g.d) :
    permitted L (attach (A.specimen (A.read w)) x) ↔ WellFormed L (erase w++x) := by
  rw [e (A.read_specimen w) x]
  simp only [permitted,attach,erase_add,returns]

end Almanac
end
end GSH.Mixed.Cold

