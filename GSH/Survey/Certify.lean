module

public import GSH.Survey.Index

@[expose] public section

/-! Every input to the arithmetic lookup is determined by
the available prefix including the activated bridges. -/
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
variable {b a : Nat}
variable {X : Type} {m : Int} {cap : Nat}
namespace Reading
variable (J : Reading F X) (n cap : Nat) (m : Int)
variable (thin : n≤50000000*s.R) (h : F.SmoothCommon S t u i)
include h thin

theorem item_eq (v : Departure T R t i b q r)
    (near : b≤s.R) (pos : 0<q) (small : q≤g.d) :
    J.item n cap m b q t i r=J.item n cap m b q u i r := by
  have close := v.margin near pos small h.ok
  have y : allowed F n t r=allowed F n u r := by
    unfold allowed
    rw [←propext (v.same near pos small h)]
    split
    · rfl
    next off => rw [pocket_same h close (v.light near pos small h.ok off) thin]
  unfold item
  rw [y,raw_same h close thin,J.known h v near pos small]

theorem report_eq (near : b≤s.R) (pos : 0<q) (small : q≤g.d) :
    J.report n cap m b q t i=J.report n cap m b q u i := by
  by_cases yes : ∃ r, Departure T R t i b q r
  · obtain ⟨r,v⟩ := yes
    rw [J.found n cap m v,J.found n cap m (v.transfer h near pos small),
      J.item_eq n cap m thin h v near pos small]
  have no : ¬∃ r, Departure T R u i b q r := by
    rintro ⟨r,v⟩
    exact yes ⟨r,v.transfer h.symm near pos small⟩
  rw [report,report,dite_eq_right yes,dite_eq_right no]

theorem input_eq : J.input n cap m t i=J.input n cap m u i := by
  simp only [input,initial h thin]
  congr 1
  funext b q
  exact J.report_eq n cap m thin h (by omega) (by omega) (by omega)

end Reading
end
end GSH.Survey
