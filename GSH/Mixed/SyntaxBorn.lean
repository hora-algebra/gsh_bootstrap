module

public import GSH.Mixed.Edition

@[expose] public section

/-!
Preservation of the continuation syntax at every actual receipt.
The representative vocabulary can be chosen before any bound on
the physical periods. Reachable histories, including malformed
closing proposals, cannot choose a representative whose ordinary
syntax is different on any pending suffix.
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
  {a c z : PortRef α M V D₀ b Aux g.d}
  {i j k q r m : Nat}

open Journal Almanac Hot
variable {K Y J : Type} {E : Ledger F}

namespace Edition
variable {u t x y z' : Incidence.Program α M V D₀ b Aux g.d}
    {l : Y} {d₀ : Bid p M V} {r₀ : Hot.Entry p.L K Y}
    {W : Edition E K Y J}


theorem extended (h : W.Sound) (known : W.fits l u)
    (v : Bid p M V) (owner : Option (Pay.Owner K)) :
    W.fits (((W.author l).decide (x++y) x.length v).command.give owner) (u++x) := by
  intro t
  rw [h.next, List.take_left]
  have e := known (x++t)
  simp only [attach,permitted,erase_add,returns,List.append_assoc] at e ⊢
  exact e

theorem issued {v : Pay.Answer K Y} (h : W.Sound) (known : W.fits r₀.1 u)
    (hit : W.agenda.focus r₀ (x++y) x.length=some (i,v)) :
    W.fits (Hot.restart p.L v).1 (u++x) := by
  obtain ⟨k,_,r⟩ := W.agenda.payment.mp hit
  obtain ⟨d,a,_⟩ := W.active k
  change (W.tag _ _ _).order.run _ _=some v at r
  rw [W.ordered a] at r
  unfold Pay.Offer.run Pay.Receipt.act at r
  split at r
  · split at r
    · cases r;exact extended h known d none
    · cases r
      exact extended h known d _
  contradiction

theorem accepted (h : W.Sound) (k : W.agenda.Born L u t r₀) :
    W.fits r₀.1 u := by
  induction k with
  | start => exact h.origin
  | application _ _ e _ ih => exact issued h ih e

theorem here (h : W.Sound) (k : W.agenda.Born L u t r₀) :
    permitted L (attach (W.prior r₀.1) t) :=
  (accepted h k t).mpr k.segment.1

end Edition
end
end GSH.Mixed.Cold
