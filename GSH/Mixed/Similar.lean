module

public import GSH.Mixed.Copy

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
  {a c z : PortRef α M V D₀ b Aux g.d}
  {i j k q r m : Nat}

open Journal Hot
variable {t t' x y : Incidence.Program α M V D₀ b Aux g.d}

variable {J : Dispatching F} {E : Ledger F} {A : AuditCap α M (Record D₀ M V b Aux) g.d}
    {u : Start p M V} {o : Ticket p M V} {d₀ : Bid p M V}

structure Covered (J : Dispatching F) (E : Ledger F)
    (A : AuditCap α M (Record D₀ M V b Aux) g.d) : Prop where
  all : ∀ ⦃w v⦄, A.read w=A.read v → Snapshot J E w v
  view : ∀ ⦃w v⦄, A.read w=A.read v → A.View w v

def Similar (J : Dispatching F) (E : Ledger F) (A : AuditCap α M (Record D₀ M V b Aux) g.d)
    (w v : Journal α M (Record D₀ M V b Aux) g.d) :=
  Covered J E A ∧ A.read w=A.read v

theorem Covered.exists (J : Dispatching F) (E : Ledger F) (hv : Listed V)
    (B : AuditCap α M (Record D₀ M V b Aux) g.d) :
    ∃ A, Covered J E A ∧ ∀ ⦃w v⦄, A.read w=A.read v → B.View w v := by
  obtain ⟨A,h,k,r⟩ := Snapshot.prior J E hv B
  exact ⟨A,⟨h,r⟩,k⟩

theorem Covered.fits (e : Covered J E A) : F.Supports A := Snapshot.supports e.all



open Almanac
namespace Similar
variable (h : Similar J E A w v)
include h

theorem symm : Similar J E A v w := ⟨h.1,h.2.symm⟩

theorem get : Snapshot J E w v := h.1.all h.2

theorem same (x : Journal α M (Record D₀ M V b Aux) g.d) : A.read (w++x)=A.read (v++x) :=
  by rw [A.read_append,A.read_append,h.1.view h.2]

theorem ok : permitted L (attach w t) ↔ permitted L (attach v t) := h.get.1 t

theorem residue (t : Incidence.Program α M V D₀ b Aux g.d) (i : Nat) :
    (point w t i:Int)%U.total=(point v t i:Int)%U.total := h.get.2.1.atCut t i

theorem origin : (headAt w:Int)%U.total=(headAt v:Int)%U.total :=
  h.get.2.1.base []

theorem seen (k : permitted L (attach w t)) (le : i≤headAt t) :
    Attend (F.changed (attach w t)) (headAt w+i) ↔ Attend (F.changed (attach v t)) (headAt v+i) :=
  by simpa only [k,h.ok.mp k,true_and] using iff_of_eq (h.get.2.2.1 le)

theorem cumulative (k : permitted L (attach w t)) (le : i≤headAt t) :
    block (F.changed (attach w t)) (headAt w+i)+block (F.changed (attach v t)) (headAt v) =
    block (F.changed (attach v t)) (headAt v+i)+block (F.changed (attach w t)) (headAt w) := by
  induction i with
  | zero => exact Nat.add_comm ..
  | succ i ih =>
    have l := ih (by omega)
    have inc (P : Line) (x : Nat) :
        block P (x+1)=block P x+if Attend P (x+1) then 1 else 0 :=
      duration_step P (x+1)
    rw [←Nat.add_assoc (headAt w) i,←Nat.add_assoc (headAt v) i,
      inc _ (headAt w+i),inc _ (headAt v+i),Nat.add_assoc (headAt w) i 1,
      Nat.add_assoc (headAt v) i 1,h.seen k le]
    omega

theorem beat (t : Incidence.Program α M V D₀ b Aux g.d) (i : Nat) :
    E.beat w t i+E.beat v t 0=E.beat v t i+E.beat w t 0 := by
  unfold Ledger.beat
  by_cases k : permitted L (attach w t)
  · simp only [k,h.ok.mp k,ite_true,start]
    exact h.cumulative k (gap.valid t i)
  simp only [k,mt h.ok.mpr k,ite_false]

theorem elapsed_read (k : permitted L (attach w t)) (i : Nat) :
    elapsed (F.changed (attach w t)) (headAt w) (point w t i)=
      elapsed (F.changed (attach v t)) (headAt v) (point v t i) := by
  have u := h.cumulative k (gap.valid t i)
  rw [elapsed,elapsed,point,point,h.seen k (gap.valid t i)]
  omega

end Similar
end
end GSH.Mixed.Cold

