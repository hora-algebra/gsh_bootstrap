module

public import GSH.Mixed.Geom.ArriveCharge
public import GSH.Settling.Across

@[expose] public section

/-! The universal right table stripped to what is needed at U.
Its initial counting site need not be presented by the original
physical center. In particular, compression may change the
left guard while leaving this first site unchanged. -/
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


variable {j' q' i' y : Nat}


structure WindowOffer (F : Almanac T R s C L Y) (t : Tape A M Y g.d)
    (i q : Nat) (ahead : Out p M V) (post : Option Nat) : Prop where
  ranks : Ranks p s.δ s.g
  first : Alive (F.line t) i
  every : ∀ x, (F.line t).Visible s.δ i x →
    let msg := ahead.1.options (key p (F.line t) s.δ i x)
    msg.applies (F.line t) s.δ x q ∧ Dossier.OnTarget post msg.goal

theorem Recipient.window (h : Recipient F t j q ahead post slack)
    (hit : i=(F.line t).pick (gate s ahead j)) (live : i<F.stop t) :
    WindowOffer F t i q ahead post := by
  subst i
  exact ⟨h.ranks,⟨live,(search _ _ _).yes live⟩,h.every⟩

namespace WindowOffer
variable (h : WindowOffer F t i q ahead post)
include h

theorem charge (wf : WellFormed L t) :
    Alive (F.line t) q ∧
    (F.line t).clock s.δ i+5*(((p.L.H+1)/2)*s.δ)≤(F.line t).clock s.δ q :=
  due_minimum (h.every i ⟨h.first.1,h.first.2,Nat.le_refl _,Nat.le_add_right ..⟩).1
    (F.measured _ wf)

theorem later (wf : WellFormed L t) (long : 1≤p.L.H) : i<q := by
  apply Nat.lt_of_not_ge
  intro no
  have := (F.line t).ordered s.δ no
  have := Nat.mul_le_mul_right s.δ (show 1≤(p.L.H+1)/2 by omega)
  have := (F.measured _ wf).pos
  have := (h.charge wf).2
  omega

theorem cut (wf : WellFormed L t) (ok : WellFormed L u)
    (fin : F.Final) (long : 121≤p.L.H) (past : SamePast t u q) :
    WindowOffer F u i q ahead post := by
  obtain ⟨yes,charge⟩ := h.charge wf
  have e := fin.shared wf ok past yes
  have early := Nat.le_of_lt (h.later wf (by omega))
  have size : (F.line t).clock s.δ i+300*s.δ<(F.line t).clock s.δ q := by
    have := Nat.mul_le_mul_right s.δ (show 61≤(p.L.H+1)/2 by omega)
    have := (F.measured _ wf).pos
    omega
  refine ⟨h.ranks,⟨Nat.lt_of_le_of_lt early e.other,(e.same _ early).symm.trans h.first.2⟩,?_⟩
  intro x seen
  have late : x<q := by
    rw [e.clock yes.2 early,e.clock yes.2 (Nat.le_refl _)] at size
    apply Nat.lt_of_not_ge
    intro no
    have := (F.line u).ordered s.δ no
    have := seen.close
    omega
  have valid := (e.visible yes.2 (Nat.le_of_lt late)).mpr seen
  have eq := e.slot (δ:=s.δ) yes.2 early (Nat.le_of_lt late)
  obtain ⟨name,target⟩ := h.every x valid
  dsimp only [key] at name target ⊢
  rw [←eq]
  exact ⟨(HName.exposed e yes.2 (Nat.le_refl _) (Nat.le_of_lt late)).mp name,target⟩

end WindowOffer
end
end GSH.Settling

