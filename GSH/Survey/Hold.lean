module

public import GSH.Survey.Post

@[expose] public section

/-! Exact correspondence with the post which would curtail
a terminal inquiry. In both cases the break itself and the
presence of the post are known in time. -/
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
open GSH.Sites
variable {W : Timeline T R s C L Y}
namespace Departure
variable (v : Departure T R t i b q r)
    (near : b≤s.R) (pos : 0<q) (small : q≤g.d)
include v near pos small

theorem margin (h : F.highOK S t i) :
    r+100000000*s.R≤(F.line t).next i := by
  have v := (immediate (W:=F.actual t h.1) (v.trial F.space near pos small _)
    h.2.1.2 h.2.2.2.1).1
  change r+s.δ≤(F.line t).next i+10*s.R at v
  have := F.space.large
  omega

theorem suppressed (h : F.highOK S t i) :
    blocked F t r ↔ Suppress (F.actual t h.1).ends r ((F.line t).next i) := by
  let W := F.actual t h.1
  have := F.space.facts
  have := F.space.room
  have := F.space.large
  constructor
  · rintro ⟨c,_,active,p,u⟩
    have bound : W.line.next i≤place s c := by
      by_cases before : place s c<W.stop
      · have e : W.line.post (place s c) := (W.post _).mpr ⟨_,active,rfl⟩
        exact W.line.must before e i (by have := v.size;unfold place;omega)
      have live : W.line.next i<W.stop := h.2.2.2.1
      omega
    apply (immediate (W:=W) (v.trial F.space near pos small _) h.2.1.2 h.2.2.2.1).2
    unfold place at bound
    omega
  rintro ⟨c,post,_,e,_⟩
  have a := W.ends.close c (W.chart.designated _ post)
  change W.ends.br c = r at e
  exact ⟨c,h.1,post,by omega,by omega⟩

theorem light (h : F.highOK S t i) (off : ¬blocked F t r) :
    Lit F t r ((F.line t).next i) := by
  obtain ⟨z,sig,wide,_,a|a⟩ := (v.known h near pos small).anchor
  · exact ⟨z,sig,wide,a⟩
  exact (off ((v.suppressed near pos small h).mpr a)).elim

theorem same (h : F.SmoothCommon S t u i) : blocked F t r ↔ blocked F u r := by
  have y := v.margin near pos small h.ok
  have := F.space.room
  constructor
  · rintro ⟨c,_,k,p,z⟩
    exact ⟨c,h.wf,(h.history.choice _ (by omega)).mp k,p,z⟩
  rintro ⟨c,_,k,p,z⟩
  exact ⟨c,h.ok.1,(h.history.choice _ (by omega)).mpr k,p,z⟩

end Departure
end
end GSH.Survey
