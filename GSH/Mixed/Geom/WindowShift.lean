module

public import GSH.Mixed.Geom.WindowOffer

@[expose] public section

/-! Transport all visible offer ranks from one compressed center
to another via a common post and site suffix. -/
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

namespace WindowOffer
variable (h : WindowOffer F t i q ahead post)
include h

theorem shift (shared : Boundary.Suffix F t u j j')
    (long : 1≤p.L.H)
    (a : i=(F.line t).pick (gate s ahead j))
    (b : i'=(F.line u).pick (gate s ahead j'))
    (eq : q+j'=q'+j) :
    WindowOffer F u i' q' ahead post := by
  subst i
  subst i'
  let y := (F.line t).pick (gate s ahead j)
  let z := (F.line u).pick (gate s ahead j')
  have same : y+j'=z+j := Shield.offer_same (Dispatch.bit s ahead.2) shared.shield
  have stop : (F.line t).bound+j'=(F.line u).bound+j := shared.shield.stop
  have live : y<(F.line t).bound := h.first.1
  have other : z<(F.line u).bound := by omega
  have early : j≤y := by
    have le : min (gate s ahead j) (F.line t).bound≤y := (search _ _ _).lower
    unfold gate GSH.Sites.front at le
    omega
  refine ⟨h.ranks,⟨other,(search _ _ _).yes other⟩,?_⟩
  intro x seen
  have late : z≤x := seen.after
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (show j'≤x by omega)
  obtain ⟨n,e⟩ := Nat.exists_eq_add_of_le
    (Nat.le_trans early (Nat.le_of_lt (h.later shared.ha long)))
  obtain ⟨prior,slots,_⟩ := move_name shared.symm (Dispatch.bit s ahead.2) seen
  obtain ⟨_,_,send⟩ := move_name shared (Dispatch.bit s ahead.2) prior
  obtain ⟨⟨fresh,req⟩,on⟩ := h.every _ prior
  dsimp only [key,gate] at fresh req on ⊢
  rw [slots]
  refine ⟨⟨fresh,?_⟩,on⟩
  rw [show q'=j'+n by omega]
  rw [e] at req
  exact send _ _ req

end WindowOffer
end
end GSH.Settling

