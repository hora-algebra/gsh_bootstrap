module

public import GSH.Mixed.Geom.SoftNames

@[expose] public section

/-! Every rank in an addressed offer survives replacing a suffix
while retaining a sufficiently long common prefix. -/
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

namespace Recipient
variable (r : Recipient F t j q ahead post slack)
include r

theorem expose (h : (F.line t).Exposed (F.line u) x)
    (now : (F.line t).site x)
    (le : (F.line t).pick (gate s ahead j)≤x)
    (far : (F.line t).clock s.δ ((F.line t).pick (gate s ahead j))+300*s.δ<
      (F.line t).clock s.δ x)
    (through : q≤x) : Recipient F u j q ahead post slack := by
  refine ⟨r.ranks,r.later,clear_before h le r.clear,?_⟩
  intro z seen
  obtain ⟨early,visible,eq⟩ := visible_before h now le far seen
  have same : optionAt F u ahead j z=optionAt F t ahead j z := by
    unfold optionAt key
    rw [eq]
  rw [same]
  obtain ⟨named,on⟩ := r.every z visible
  exact ⟨(HName.exposed h now through (Nat.le_of_lt early)).mp named,on⟩

theorem renew (old : WellFormed L t) (new : WellFormed L u)
    (ready : (F.line t).pick (gate s ahead j)≤i) (same : Inward F t u i cost)
    (enough : 300≤cost)
    (within : (F.line t).clock s.δ q≤(F.line t).clock s.δ i+cost*s.δ) :
    Recipient F u j q ahead post slack := by
  obtain ⟨x,past,late,live,other,site,_,far⟩ := same
  have open₀ := Timeline.exposed (A:=F.actual t old) (B:=F.actual u new)
    (P:=F.P) (o:=F.o t) (o':=F.o u) past live other rfl rfl site
  refine r.expose open₀ site (by omega) ?_ ?_
  · have := Nat.mul_le_mul_right s.δ enough
    have := (F.line t).ordered s.δ ready
    omega
  apply Nat.le_of_not_gt
  intro no
  have := (F.line t).ordered s.δ (Nat.le_of_lt no)
  omega

theorem renew_all (old : WellFormed L t) (new : WellFormed L u)
    (ready : (F.line t).pick (gate s ahead j)≤i) (same : Inward F t u i cost)
    (enough : 3000*p.L.H+2000≤cost) :
    Recipient F u j q ahead post slack := by
  have live : (F.line t).pick (gate s ahead j)<(F.line t).bound := by
    obtain ⟨x,_,late,live,_⟩ := same
    exact Nat.lt_trans (Nat.lt_of_le_of_lt ready late) live
  have first : (F.line t).Visible s.δ ((F.line t).pick (gate s ahead j))
      ((F.line t).pick (gate s ahead j)) :=
    ⟨live,(search _ _ _).yes live,Nat.le_refl _,Nat.le_add_right ..⟩
  apply r.renew old new ready same (by omega)
  have upper := budget (r.every _ first).1 (F.measured t old)
  exact Nat.le_trans upper (Nat.add_le_add ((F.line t).ordered s.δ ready)
    (Nat.mul_le_mul_right _ enough))

end Recipient

end
end GSH.Settling
