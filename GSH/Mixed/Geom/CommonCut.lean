module

public import GSH.Mixed.Geom.ViewFirst
public import GSH.Mixed.Geom.Inward

@[expose] public section

/-! The history preceding a donor cut can be fixed before
considering arbitrary extensions. The site witnessing the common
horizon freezes the clocks on the full prior region. -/
set_option autoImplicit false
namespace GSH.Joining
open Mixed Mixed.Cold
open GSH.Avoider GSH.Recall GSH.Mixed.Geom Geom.Tape
open scoped Classical
noncomputable section

variable {α M V D : Type} {L : Nat} {g : RawScale} {T : Action α M V}
  {R : Raw α g} {s : GSH.Sites.Scale} {C : Code α M}
  {t u v w l r l' r' : Geom.Tape α M D g.d} {a b i j k n m p q z : Nat}
  {F : Almanac T R s C L D} {f : Frame α M D g.d}

variable {x y i' j' z' : Nat}


structure CommonCut (F : Almanac T R s C L D) (t l w : Geom.Tape α M D g.d)
    (j k : Nat) : Prop where
  whole : t=l++w
  prefix_ok : WellFormed L l
  size : headAt l=j+k
  port : Viewport F t w j k 300 343

theorem fixed_view (wf : WellFormed L t)
    (far : (F.line t).clock s.δ j+302*s.δ≤(F.line t).clock s.δ q) :
    ∃ k l w, CommonCut F t l w j k := by
  obtain ⟨k,w,h⟩ := viewport wf far
  obtain ⟨l,e,p,a⟩ := h.left
  exact ⟨k,l,w,e,p,a,h⟩

theorem concurrent (fin : F.Final) (old : WellFormed L t) (new : WellFormed L u)
    (past : SamePast t u q) (live : q<F.stop t) (hit : (F.line t).site q) (i : Nat)
    (lo : i≤q) : (F.line t).clock s.δ i=(F.line u).clock s.δ i := by
  have h := fin.shared old new past ⟨live,hit⟩
  have first := Line.causal (F.line t) s.δ (Nat.zero_le q) h.live h.other hit
    (fun _ _ r => h.same _ r)
  have later := Line.causal (F.line t) s.δ lo h.live h.other hit (fun _ _ r => h.same _ r)
  rw [Line.clock_zero,Line.clock_zero] at first
  omega

namespace CommonCut
variable (h : CommonCut F t l w j k)
include h

theorem whole_ok : WellFormed L t := h.whole.symm ▸ h.prefix_ok.append h.port.right

theorem before (far : (F.line t).clock s.δ j+343*s.δ<(F.line t).clock s.δ q) :
    headAt l<q := by
  apply Nat.lt_of_not_ge
  intro lo
  have p := h.port.early
  unfold Short at p
  have := h.size
  have := (F.line t).ordered s.δ (show q≤j+k by omega)
  omega

end CommonCut
end
end GSH.Joining
