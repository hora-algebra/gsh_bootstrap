module

public import GSH.Mixed.CommonSite

@[expose] public section

/-!
After the last tagged edge, count full default steps between
arbitrary cuts. A mate whose finish lies after a queried visit
can alter only a recent row.
-/
set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Geom.Tape Avoider GSH.Recall
open scoped Classical
noncomputable section
variable {α β M D V : Type} {d L : Nat} {g : RawScale} {s : GSH.Sites.Scale}

variable {T : Action α M V} {R : Raw α g} {C : Code α M}
    {F : Almanac T R s C L D} {q i j k r : Nat}
    {t u : Tape α M D g.d} {w v : Journal α M D g.d}


theorem blocks_later {P : Line} (lo : i<block P j) :
    P.chart.step (P.pick 0) i≤j ∧ Attend P (P.chart.step (P.pick 0) i) := by
  have h := P.lt_label.mp lo
  exact ⟨h.1,h.2,i,rfl⟩

theorem nextBlock {P : Line} (lo : block P i<block P j) :
    i<P.chart.step (P.pick 0) (block P i) := by
  have late := (blocks_later lo).2
  have w : P.label (P.pick 0) i≤block P i := Nat.le_refl _
  have c := P.label_le.mp w
  have := late.1
  omega

theorem Pending.spend (F : Almanac T R s C L D) (ok : Almanac.permitted L w)
    (h : Pending w r) (after : r≤i)
    (spent : block (F.changed w) i+k<block (F.changed w) j) :
    (F.changed w).clock s.δ i+5*(k*s.δ)≤(F.changed w).clock s.δ j := by
  let Q := F.changed w
  let P := F.line (Journal.erase w)
  let u := Q.chart.step (Q.pick 0) (block Q i)
  have lo : block Q i<block Q j := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) spent
  have hu : i<u := nextBlock lo
  have vu : Attend Q u := (blocks_later lo).2
  have hit : Q.chart.step u k≤j ∧ Attend Q (Q.chart.step u k) := by
    unfold u
    rw [←Chart.step_add]
    exact blocks_later spent
  have step : Q.chart.step u k=P.chart.step u k :=
    (h.after P).orbit (by omega) k
  rw [step] at hit
  have long : P.clock s.δ u+5*(k*s.δ)≤P.clock s.δ (P.chart.step u k) :=
    (F.measured _ ok).interval_low vu.alive.2 hit.2.1
  have a := P.ordered s.δ (Nat.le_of_lt hu)
  have b := P.ordered s.δ hit.1
  rw [Almanac.changed,Journal.cost,Journal.cost]
  exact Nat.le_trans (Nat.add_le_add_right a _) (Nat.le_trans long b)

theorem Pending.short (F : Almanac T R s C L D) (ok : Almanac.permitted L w)
    (h : Pending w r) (after : r≤i)
    (near : j≤i+101*s.δ) :
    block (F.changed w) j ≤ block (F.changed w) i+21 := by
  by_cases lt : i<j
  · apply Nat.le_of_not_gt
    intro late
    have := h.spend F ok after late
    have := (F.changed w).at_most s.δ (Nat.le_of_lt lt)
    have := F.space.facts
    omega
  exact Nat.le_trans ((F.changed w).label_mono (Nat.le_of_not_gt lt))
    (Nat.le_add_right _ 21)

open GSH.Incidence GSH.Mixed.PacketSpec
variable {p : Param} {U : GSH.Beacon.Tables p} {s₀ b : Nat}
  {D₀ : GSH.Beacon.Ports U s₀} {Aux : Type}
  {F : Almanac T R s C L (Record D₀ M V b Aux)}
  {w v : Journal α M (Record D₀ M V b Aux) g.d}
  {a c : PortRef α M V D₀ b Aux g.d}

theorem PortRef.Known.early_site (h : a.Known L (Journal.erase w))
    (ok : Almanac.permitted L w) (seen : (F.changed w).site q)
    (early : q≤a.output) :
    q<a.input+100*s.δ := by
  obtain ⟨u,f,v,k,b,e,_⟩ := Spot.installed (A:=F.actual _ ok) h
  rw [←e] at early
  apply Nat.lt_of_not_ge
  intro le
  exact k.void (by unfold halt;omega) (Nat.lt_of_le_of_lt early k.slot_before.2.2) seen

namespace CommonSite
variable (h : CommonSite F r w v q)
include h

theorem beyond (k : a.Mate c L (Journal.erase w)) (after : r≤a.output)
    (old : block (F.changed w) a.output + 22 ≤ block (F.changed w) q) :
    c.output<q := by
  apply Nat.lt_of_not_ge
  intro bad
  have := k.2.1.early_site (F:=F) h.first h.here.2 bad
  have := k.positions
  have := F.space.facts
  have := F.space.large
  have := h.pending.short F h.first after (show q≤a.output+101*s.δ by omega)
  omega

omit h in
theorem is_after (old : block (F.changed w) i < block (F.changed w) q) : i<q :=
  Nat.lt_of_not_ge (fun le => Nat.not_le_of_lt old ((F.changed w).label_mono le))

theorem opening (u : a.Open L (Journal.erase w)) (early : a.output<q) :
    a.Open L (Journal.erase v) := by
  have pos := F.space.facts
  refine ⟨u.1.from_past h.same early,?_⟩
  rintro ⟨z,k⟩
  exact u.2 ⟨z,k.1.from_past h.same.symm (Nat.lt_trans (k.order (by omega)) early),
    u.1,k.2.2⟩

theorem mate (k : a.Mate c L (Journal.erase w)) (after : r≤a.output)
    (old : block (F.changed w) a.output + 22 ≤ block (F.changed w) q) :
    a.Mate c L (Journal.erase v) :=
  ⟨k.1.from_past h.same (is_after (w:=w) (F:=F) (by omega)),
    k.2.1.from_past h.same (h.beyond k after old),k.2.2⟩

theorem owns (k : a.Own c L (Journal.erase w)) (after : r≤a.output)
    (old : block (F.changed w) a.output + 22 ≤ block (F.changed w) q) :
    a.Own c L (Journal.erase v) := by
  rcases k with ⟨l,rfl⟩|m
  · have early := is_after (w:=w) (F:=F) (q:=q) (i:=a.output) (by omega)
    refine Or.inl ⟨⟨h.opening l.1 early,?_⟩,rfl⟩
    rintro ⟨z,e⟩
    rw [h.same_block (Nat.le_of_lt early),h.same_block (Nat.le_refl _)] at old
    exact l.2 ⟨z,h.symm.mate e after old⟩
  exact Or.inr (h.mate m after old)

theorem resolved (k : a.Own c L (Journal.erase w)) (after : r≤a.output)
    (old : block (F.changed w) a.output + 22 ≤ block (F.changed w) q) :
    c.output<q := by
  rcases k with ⟨_,rfl⟩|m
  · exact is_after (w:=w) (F:=F) (by omega)
  exact h.beyond m after old

end CommonSite

theorem PortRef.Own.span (k : a.Own c L (Journal.erase w))
    (F : Almanac T R s C L (Record D₀ M V b Aux))
    (ok : Almanac.permitted L w) (pending : Pending w r) (after : r≤a.output) :
    block (F.changed w) c.output ≤ block (F.changed w) a.output + 22 := by
  rcases k with ⟨_,rfl⟩|m
  · omega
  let Q := F.changed w
  apply Nat.le_of_not_gt
  intro late
  obtain ⟨le,h⟩ := blocks_later late
  have := m.2.1.early_site (F:=F) ok h.alive.2 le
  have := m.positions
  have := F.space.facts
  have := F.space.large
  let n := block Q a.output + 22
  let x := Q.chart.step (Q.pick 0) n
  have c0 : block Q x=n+1 := Q.visit rfl h.1
  have c1 := pending.short F ok after (show x≤a.output+101*s.δ by unfold x n Q;omega)
  change block Q x ≤ block Q a.output + 21 at c1
  unfold n at c0
  omega

end
end GSH.Mixed.Cold
