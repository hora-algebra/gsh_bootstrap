module

public import GSH.Survey.Reset

@[expose] public section

/-! Detect the first gap at which a clean periodic spelling
fails. A marked letter at this gap causes the same failure.
No unbounded search distance is stored in an output. -/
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

structure Departure (T : Action A M V) (R : Raw A g) (t : Tape A M Y g.d)
    (i b q r : Nat) : Prop where
  size : i+b+q≤r
  unmarked : Geom.Unmarked (Tape.observed T R t) (i+b) r
  period : GSH.Sites.Per (Tape.observed T R t) (i+b) r q
  endAt : Tape.observed T R t r ≠ Tape.observed T R t (r-q)
  last : r≤headAt t

namespace Departure
variable (v : Departure T R t i b q r)
include v

theorem first {j : Nat} (h : Departure T R t i b q j) : r≤j := by
  apply Nat.le_of_not_gt
  intro lt
  have := h.size
  apply h.endAt
  have e := v.period (j-q) (by omega) (by omega)
  rwa [Nat.sub_add_cancel (by omega)] at e

theorem unique (h : Departure T R t i b q j) : r=j := Nat.le_antisymm (v.first h) (h.first v)

theorem trial (scale : Wide s g.d L) (near : b≤s.R) (pos : 0<q) (small : q≤g.d)
    (stop : Nat) :
    GSH.Sites.Trial s (Tape.observed T R t) stop i r :=
  ⟨i+b,q,by omega,pos,by have := scale.align;omega,v.period,fun _ _ => v.endAt⟩

theorem known (h : F.highOK S t i) (near : b≤s.R) (pos : 0<q) (small : q≤g.d) :
    GSH.Sites.Known (F.actual _ h.1).ends i r ((F.line t).next i) := by
  let W := F.actual _ h.1
  exact W.ends.next_ok W.signals W.space.large ((W.site _).mp h.2.1.2) h.2.2.2.1
    (v.trial F.space near pos small _)

theorem transfer (h : F.SmoothCommon S t u i) (near : b≤s.R) (pos : 0<q) (small : q≤g.d) :
    Departure T R u i b q r := by
  have reach := (v.known h.ok near pos small).through
  have := F.space.align
  have eq : ∀ x, x≤r → Tape.observed T R t x=Tape.observed T R u x :=
    fun _ lt => h.past.observed T (by omega)
  refine ⟨v.size,?_,?_,?_,?_⟩
  · intro x k l
    rw [←eq _ (by omega)]
    exact v.unmarked x k l
  · intro x k l
    rw [←eq _ (by omega),←eq _ (by omega)]
    exact v.period x k l
  · rw [←eq _ (Nat.le_refl _),←eq _ (Nat.sub_le _ _)]
    exact v.endAt
  unfold headAt
  have := h.past.lengths
  omega

end Departure

theorem arc (F : Almanac T R s C L Y) (b q : Nat) :
    Arc (fun (t : Tape A M Y g.d) i r => Departure T R t i b q r) := by
  have v : Probe (Tape.observed (D:=Y) T R) := Probe.observed T F.ha F.hm R
  have dots := ((Arc.limit b).two (v.map (fun x => x.2≠none)).current.right And).between Arc.positive
  have matchAt := v.two (v.sub q) (· ≠ ·)
  have bad := ((Arc.limit (b+q)).two matchAt.current.right And)
  apply ((bad.first).two dots (fun a c => a ∧ ¬c)).iff
  intro t i r _ last
  constructor
  · rintro ⟨⟨⟨width,stop⟩,line⟩,clean⟩
    refine ⟨by omega,?_,?_,stop,last⟩
    · intro j lo hi
      exact Classical.byContradiction fun no => clean ⟨j,by omega,by omega,⟨lo,no⟩,hi⟩
    intro j lo hi
    exact Classical.byContradiction fun no =>
      line ⟨j+q,by omega,hi,by omega,by rwa [Nat.add_sub_cancel]⟩
  intro f
  refine ⟨⟨⟨by have := f.size;omega,f.endAt⟩,?_⟩,?_⟩
  · rintro ⟨j,_,hi,lo,no⟩
    have x := f.period (j-q) (by omega) (by omega)
    rw [Nat.sub_add_cancel (by omega)] at x
    exact no x
  rintro ⟨j,_,_,⟨lo,no⟩,hi⟩
  exact no (f.unmarked j lo hi)

end
end GSH.Survey
