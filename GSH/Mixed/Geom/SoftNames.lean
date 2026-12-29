module

public import GSH.Mixed.Geom.SoftPaid
public import GSH.Mixed.PacketPrefix
public import GSH.Settling.Address

@[expose] public section

/-! A first high offer and its clearance are determined before
the later comparison site. The same is true for the complete
set of ranks, once the cost margin is strictly above 300δ. -/
set_option autoImplicit false

namespace GSH.Settling

open Mixed Mixed.Cold Mixed.Geom Mixed.Geom.Tape Mixed.PacketSpec Avoider Recall Dispatch
open scoped Classical
noncomputable section

variable {A M V Y : Type} {T : Action A M V} {p : Param}
    {s : GSH.Sites.Scale} {g : RawScale} {R : Raw A g} {C : Code A M}
    {L i j q k x δ d rank cost slack start front : Nat} {F : Almanac T R s C L Y}
    {t u : Tape A M Y g.d} {post : Option Nat} {ahead : Out p M V}
    {P Q : Recall.Line} {opt : HName p}

theorem clear_before
    (h : P.Exposed Q x) (le : P.pick front≤x) (free : P.Clear front slack) :
    Q.Clear front slack := by
  have live := Nat.lt_of_le_of_lt le h.live
  have step : IsFirst P.site P.bound front (P.pick front) := search _ _ _
  have := step.lower
  have := free _ live (step.yes live)
  intro i _ mark
  by_cases early : i≤x
  · exact free i (Nat.lt_of_le_of_lt early h.live) ((h.same i early).trans mark)
  omega

theorem visible_before (h : P.Exposed Q x) (now : P.site x)
    (le : P.pick front≤x)
    (far : P.clock δ (P.pick front)+300*δ<P.clock δ x)
    (seen : Q.Visible δ (Q.pick front) i) :
    i<x ∧ P.Visible δ (P.pick front) i ∧
    P.slot δ (P.pick front) i=Q.slot δ (Q.pick front) i := by
  have eq := (h.pick front).eq le
  rw [h.clock now le,h.clock now (Nat.le_refl _),eq] at far
  have early : i<x := by
    apply Nat.lt_of_not_ge
    intro bad
    have := Q.ordered δ bad
    have := seen.close
    omega
  rw [←eq] at seen ⊢
  exact ⟨early,(h.visible now (Nat.le_of_lt early)).mpr seen,
    h.slot now le (Nat.le_of_lt early)⟩

theorem budget (ok : opt.applies P δ i q) (metric : P.Measured δ d) :
    P.clock δ q≤P.clock δ i+(3000*p.L.H+2000)*δ := by
  have count := Nat.mul_le_mul_right δ
    (show opt.count.val≤30*p.L.H by have := opt.count.isLt;omega)
  rw [Nat.mul_assoc] at count
  rw [Nat.add_mul, Nat.mul_assoc 3000]
  have hits := ok.2
  unfold HName.goal at hits
  split at hits
  · obtain ⟨live,_,e⟩ := hits
    have := metric.interval_high_live (show P.chart.step i opt.count.val<P.bound by rwa [e])
    rw [e] at this
    omega
  · obtain ⟨_,name⟩ := hits
    have a := metric.interval_high_live name.reference_live
    have b := name.maxCost
    dsimp at a b
    omega

end
end GSH.Settling
