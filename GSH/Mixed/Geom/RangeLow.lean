module

public import GSH.Mixed.Geom.SoftRenew
public import GSH.Mixed.Geom.ParallelOrbit
public import GSH.Mixed.Core.SharedRanks

@[expose] public section

/-! Uniform low addresses. The origin in the donor can be a
hypothetical post, with no site and no post on the donor line. -/
set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Geom.Tape Avoider GSH.Recall GSH.Incidence GSH.Mixed.PacketSpec
open scoped Classical
noncomputable section

variable {α M V Aux : Type} {p : Param} {U : GSH.Beacon.Tables p} {n b L : Nat}
  {D : GSH.Beacon.Ports U n} {g : RawScale} {T : Action α M V}
  {R : Raw α g} {s : GSH.Sites.Scale} {C : Code α M}
  {F : Almanac T R s C L (Record D M V b Aux)}
  {a a' c c' z z' : PortRef α M V D b Aux g.d}
  {t u v w l r : Incidence.Program α M V D b Aux g.d}
  {x y i j k q h₀ d i' j' : Nat}


variable {m j₀ i₀ q' : Nat}
  {name : VName p} {address : Line.Name}
  {π : Journal α M (Record D M V b Aux) g.d}

namespace LowParallel
variable (same : LowParallel F l r w k)
include same

theorem named (a : (F.line (l++w)).Names s.δ (headAt l+prospect s k w) q address)
    (large : 2≤address.count) (eq : q+headAt r=q'+headAt l) :
    (F.line (r++w)).Names s.δ (headAt r+prospect s k w) q' address := by
  have m := F.measured _ same.old
  have m' := F.measured _ same.new
  have b := (F.line (l++w)).chart.order_time (m:=0)
    (Nat.zero_le address.count) (headAt l+prospect s k w)
  have c := a.before
  change headAt l+prospect s k w≤_ at b
  have early : headAt l≤q := by omega
  obtain ⟨u,e⟩ := Nat.exists_eq_add_of_le early
  rw [e] at a
  rw [show q'=headAt r+u by omega]
  apply (Line.names_suffix (P:=F.line (r++w)) same.receiving.right m' _ _ _).mpr
  apply same.common.name ((F.line _).suffix_measured m _)
    ((F.line _).suffix_measured m' _) (Nat.le_refl _) large
  exact (Line.names_suffix (P:=F.line (l++w)) same.receiving.left m _ _ _).mp a

theorem few (a : (F.line (l++w)).Fewer (headAt l+prospect s k w) m q)
    (live : q<F.stop (l++w)) (eq : q+headAt r=q'+headAt l) :
    (F.line (r++w)).Fewer (headAt r+prospect s k w) m q' := by
  have old := ((F.line (l++w)).fewer_iff (Nat.le_of_lt live)).mp a
  have now : q'<(F.line (r++w)).bound := by
    change q'<F.stop (r++w)
    have := same.stop
    omega
  have step := same.steps (Nat.le_refl _) m
  exact ((F.line (r++w)).fewer_iff (Nat.le_of_lt now)).mpr (by omega)

theorem later_orbit (late : headAt l+prospect s k w<i) (live : i<F.stop (l++w))
    (post : (F.line (l++w)).post i) (run : (F.line (l++w)).chart.step i m=q) :
    ∃ d, (F.line (l++w)).chart.step (headAt l+prospect s k w) d=q := by
  obtain ⟨_,e,_,_,_,z,hit⟩ := same.witness late live post
  have step := same.steps (Nat.le_refl _) z
  rw [hit] at step
  refine ⟨z+m,?_⟩
  rw [(F.line (l++w)).chart.step_add,
    show (F.line (l++w)).chart.step (headAt l+prospect s k w) z=i by omega]
  exact run

end LowParallel

end
end GSH.Mixed.Cold
