module

public import GSH.Mixed.Geom.SoftRecipient

@[expose] public section

/-! Any visible high rank of the receipt forces a genuine late
landing even on a changed wording. -/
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



theorem due_minimum (ok : opt.applies P δ i q) (metric : P.Measured δ d) :
    Alive P q ∧ P.clock δ i+5*(((p.L.H+1)/2)*δ)≤P.clock δ q := by
  have price := Nat.mul_le_mul_right δ ok.1
  have hits := ok.2
  unfold HName.goal at hits
  split at hits
  · obtain ⟨live,start,endAt⟩ := hits
    have later := metric.interval_low start
      (show P.chart.step i opt.count.val<P.bound by rwa [endAt])
    rw [endAt] at later
    exact ⟨Orbit.alive (i:=i) ⟨live,_,endAt⟩ start,by omega⟩
  · obtain ⟨start,name⟩ := hits
    have pay := metric.interval_low start name.reference_live
    have last := name.minCost
    dsimp at pay last
    exact ⟨⟨name.alive,name.isSite⟩,by omega⟩

namespace Recipient
variable (r : Recipient F t j q ahead post slack)
include r

theorem charge_at (good : WellFormed L t)
    (live : (F.line t).pick (gate s ahead j)<F.stop t) :
    Alive (F.line t) q ∧
    (F.line t).clock s.δ ((F.line t).pick (gate s ahead j))+
      5*(((p.L.H+1)/2)*s.δ)≤(F.line t).clock s.δ q := by
  have first : (F.line t).Visible s.δ ((F.line t).pick (gate s ahead j))
      ((F.line t).pick (gate s ahead j)) :=
    ⟨live,(search _ _ _).yes live,Nat.le_refl _,Nat.le_add_right ..⟩
  exact due_minimum (r.every _ first).1 (F.measured _ good)

theorem charge (good : WellFormed L t)
    (live : (F.line t).pick (gate s ahead j)<F.stop t) :
    Alive (F.line t) q ∧ (F.line t).clock s.δ j+5*(((p.L.H+1)/2)*s.δ)≤(F.line t).clock s.δ q := by
  obtain ⟨yes,x⟩ := r.charge_at good live
  have lo : IsFirst (F.line t).site (F.stop t) (gate s ahead j) ((F.line t).pick (gate s ahead j)) :=
    search _ _ _
  have ge : j≤(F.line t).pick (gate s ahead j) := by
    have := lo.lower
    unfold gate GSH.Sites.front at *
    omega
  have := (F.line t).ordered s.δ ge
  exact ⟨yes,by omega⟩

end Recipient
end
end GSH.Settling

