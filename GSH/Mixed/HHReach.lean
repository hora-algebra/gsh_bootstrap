module

public import GSH.Rejoin.First

@[expose] public section

/-!
The right-hand rank of an agreed high dispatch is read after
the physical seam even when the first-site calculation used a
directed anchor. The unshifted lower estimate suffices until the
gap occupied by an actual flight. Throughout this gap there are
no intervening sites.
-/
set_option autoImplicit false
namespace GSH.Rejoin
open Mixed Mixed.Cold Mixed.Geom Mixed.Geom.Tape Mixed.PacketSpec Avoider Recall
open scoped Classical
noncomputable section
variable {A M V Y H E : Type} {T : Action A M V} {p : Param}
    {s : GSH.Sites.Scale} {g : RawScale} {R : Raw A g} {C : Code A M}
    {d L i j q r k z n : Nat} {F : Almanac T R s C L Y}
    {K : Dispatch.Service T p} {P : Pinning.Config E K.n K.τ}
    {S : Dispatch.Station K P} {t u : Tape A M Y g.d}
    {x y e : Int} {G : Board K H Y g.d}

theorem Ground.first_late (g₀ : Ground F t i j y d) (ok : F.okHigh S G t i) :
    j+s.δ+200*s.R≤F.firstAt S G t i := by
  let A₀ := F.actual t ok.1.1
  have v : (F.chart t).scalar i≤i+s.R := (A₀.chart.close i).2
  have high := g₀.early
  have k := F.reaches_first S G ok
  unfold Almanac.requestAt Almanac.extra at k
  have low := F.start_forward S G t i
  rcases g₀.away with eq|⟨m,n,p₀,u₀,h₀⟩
  · omega
  apply Nat.le_of_not_gt
  intro bad
  have live := F.le_visit S G ok
  have act : (F.line t).site (F.firstAt S G t i) := (search _ _ _).yes live
  exact A₀.ends.vacant A₀.signals p₀ (by omega) (by omega) live ((A₀.site _).mp act)

end
end GSH.Rejoin
