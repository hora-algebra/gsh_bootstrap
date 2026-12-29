module

public import GSH.Mixed.Keeper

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


abbrev Publication (p : Param) (M V : Type) {A : Type} (Q : Capsule A) :=
  Q.State × Start p M V

namespace Mandate
variable (F) (w) (A : AuditCap α M (Record D₀ M V b Aux) g.d)
    (d₀ : Mandate p M V)

def entered (x y : Incidence.Program α M V D₀ b Aux g.d) :=
  if d₀.aim.general then F.rebuild w d₀.history.recent x y else attach w x

@[simp] theorem entered_erase (x y : Incidence.Program α M V D₀ b Aux g.d) :
    erase (entered F w d₀ x y)=erase w++x := by
  unfold entered
  split
  · exact F.erase_rebuild ..
  simp only [attach,erase_add,returns]

theorem entered_read : Bilateral (fun x y => A.read (entered F w d₀ x y)) := by
  unfold entered
  split
  · exact F.rebuild_read ..
  exact Bilateral.left (grow w A)

theorem entered_stable {z : Incidence.Program α M V D₀ b Aux g.d}
    (h : Crossing F w x y z) :
    entered F w d₀ x y=entered F w d₀ x z := by
  unfold entered
  split
  · exact Almanac.rebuild_fixed h _
  rfl

def publish (s : A.State) (hit : Int) :
    Pay.Receipt (Content p M V) (Publication p M V A) :=
  ⟨d₀.mode,d₀.order,d₀.admit hit,fun c => (s,d₀.next hit c)⟩

def notify (t : Incidence.Program α M V D₀ b Aux g.d) (i : Nat) :
    Pay.Offer (Content p M V) (Publication p M V A) :=
  ⟨publish A d₀ (A.read (entered F w d₀ (t.take i) (t.drop i))) ((point w t i : Int)%U.total),
    capElapsed (Almanac.permitted L) F.changed p.L.d (attach w t) (headAt w) (point w t i),
    F.newer (attach w t) (point w t i)⟩

theorem announceable : Pos (notify F w A d₀) := by
  have written : Pos (fun t i => A.read (entered F w d₀ (t.take i) (t.drop i))) := by
    unfold Pos
    simp only [List.take_left,List.drop_left]
    exact entered_read ..
  have result := (written.two ((Marked.position U.pos).onSuffix w) (publish A d₀)).two
    ((F.recorded.elapsed_arc p.L.d).onSuffix w).initial Pay.Offer.mk
  apply (result.two (F.newer_marked.onSuffix w) (fun f y => f y)).congr
  intro t i _
  rw [start]
  rfl

theorem notify_stable {z : Incidence.Program α M V D₀ b Aux g.d}
    (h : Crossing F w x y z) :
    notify F w A d₀ (x++y) x.length=notify F w A d₀ (x++z) x.length := by
  unfold notify capElapsed
  simp only [List.take_left,List.drop_left,cut,ite_eq_left h.first,ite_eq_left h.second]
  rw [entered_stable F w d₀ h,h.same_newer,
    h.same_elapsed (Nat.le_add_right _ _) (Nat.le_refl _)]

end Mandate
end
end GSH.Mixed.Cold

