module

public import GSH.Survey.Pocket

@[expose] public section

/-! A reset suffices for the bounded reading, and ordinary
letters at the break are available even without the reset. -/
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
variable (h : F.SmoothCommon S t u i)
include h

theorem raw_same (close : r+100000000*s.R≤(F.line t).next i)
    (thin : n≤50000000*s.R) :
    rawWindow (T:=T) (R:=R) n t r = rawWindow (T:=T) (R:=R) n u r := by
  apply restrict_eq
  intro x a b
  have := F.space.align
  have := F.space.room
  exact h.past.observed T (by omega)

theorem pocket_same (close : r+100000000*s.R≤(F.line t).next i)
    (light : Lit F t r ((F.line t).next i)) (thin : n≤50000000*s.R) :
    pocket F n t r = pocket F n u r := by
  have e := raw_same h close thin
  unfold pocket
  rw [e]
  congr 1
  apply restrict_eq
  intro x a b
  exact stable h light (by omega)

theorem initial (thin : n≤50000000*s.R) :
    pocket F n t i = pocket F n u i :=
  pocket_same h (by have := h.metric;have := F.space.large;omega) (here h) thin

end
end GSH.Survey
