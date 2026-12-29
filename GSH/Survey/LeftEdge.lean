module

public import GSH.Service.Offset
public import GSH.Mixed.Geom.SmoothPrompt

@[expose] public section

/-! Angular observations on the whole signed grid, including
a displacement to the left of zero in a provisional estimate.
The few negative queries must still see the right-boundary
reference unless a reset intervenes. -/
set_option autoImplicit false
namespace GSH.Survey
open Mixed Mixed.Cold Mixed.Geom Mixed.Geom.Tape Mixed.PacketSpec Avoider Recall
open scoped Classical
noncomputable section
variable {A M V Y H E : Type} {T : Action A M V} {p : Param}
    {s : GSH.Sites.Scale} {g : RawScale} {R : Raw A g} {C : Code A M}
    {d L i j q r k z n : Nat} {F : Almanac T R s C L Y}
    {K : Dispatch.Service T p} {P : Pinning.Config E K.n K.τ}
    {S : Dispatch.Station K P} {t u : Tape A M Y g.d}
    {x y e : Int}
open Mix.Tiles Mix.Residues
variable (X : Tiling s) (W : Sweep A M Y d) {o : Tape A M Y d → Int}
    (o₀ : Observable (fun t => o t%X.program.S))

def trailing (x : Int) (t : Tape A M Y d) :=
  (W.points t).filter (fun z => decide (x+X.program.delay<z))

theorem trace (x : Int) (t : Tape A M Y d) :
    trailing X W x t =
      if x+X.program.delay<0 ∧ (0:Int)∈W.points t
      then 0 :: W.future 0 t 0 else W.future (x+X.program.delay).toNat t 0 := by
  have run := (W.order t).filter (fun z => decide (x+X.program.delay<z))
  unfold trailing
  split
  next h =>
    apply Geom.Ordered.ext run
    · exact List.pairwise_cons.mpr ⟨fun y mem => by have := (W.mem 0).mp mem;omega,
        W.order_future _ _ _⟩
    intro a
    rw [List.mem_filter,List.mem_cons,W.mem,decide_eq_true_eq]
    by_cases e : a∈W.points t
    · have := W.nat _ _ e
      simp only [e,true_and]
      omega
    have ne : a≠0 := fun k => e (k.symm ▸ h.2)
    simp [e,ne]
  next h =>
    apply Geom.Ordered.ext run (W.order_future _ _ _)
    intro a
    rw [List.mem_filter,W.mem,decide_eq_true_eq]
    apply and_congr_right
    intro e
    have := W.nat _ _ e
    by_cases m : a=0
    · subst a
      have y : ¬ x+X.program.delay<0 := fun he => h ⟨he,e⟩
      omega
    omega

theorem display (x : Int) (t : Tape A M Y d) (o : Int)
    (spaced : ∀ a b, a∈W.points t → b∈W.points t → a<b → a+(s.g:Int)≤b) :
    X.grid o (W.points t) x =
      Sample.display X x (Sample.sample X x o (trailing X W x t)) x := by
  unfold Tiling.grid
  rw [X.program.right (W.order t)]
  apply Sample.exact_view
  · intro z mem
    have := of_decide_eq_true (List.mem_filter.mp mem).2
    have := X.nonnegative
    omega
  apply List.Pairwise.filter
  apply (W.order t).imp_of_mem
  exact fun a b h => spaced _ _ a b h

theorem leftEdge {Z : Type} {a : Tape A M Y d → Nat → Z}
    (m : Marked a) : Observable (fun t => a t 0) :=
  m.raw.start []

end
end GSH.Survey
