module

public import GSH.Mixed.Geom.CenterSelect

@[expose] public section

/-! At a true high-to-high contact the ordinary next step
passes every indicated threshold. A compulsory post before
the threshold would have to be the output of a west, east
or crossing active support. All three are excluded. -/
set_option autoImplicit false
namespace GSH.Mixed.Geom
open GSH.Avoider GSH.High GSH.Mix.Period
open scoped Classical
noncomputable section

variable {α M V D D' : Type} {L : Nat} {g : RawScale} {T : Action α M V}
  {R : Raw α g} {s : GSH.Sites.Scale} {C : Code α M}
  {A : Timeline T R s C L D} {K : Control R} {w : Word α}
  {t u v : Tape α M D g.d} {F : Run α} {p : Prior} {i j x z : Nat}

open Tape
variable {l m r : List (Run α)} {y : Run α → Prior → D}
  {U Z : Panel K w T t} {a b c n n₂ : Nat}
  {B Q X : Group α} {q : List (Group α)} {P : Pins K}
variable {U₀ Z₀ : Panel K w T A.text} {θ : Nat}
open GSH.Recall
variable {W : Cold.Almanac T R s C L D}
  {w' : Word α} {y' : Run α → Prior → D} {A' : Timeline T R s C L D}
  {k d e p₀ origin beginAt : Nat}


theorem Approach.probe (calm : Approach A j c) (liveProbe : A.line.probe j<A.stop) :
    c+s.δ≤A.line.probe j+11*s.R := by
  have pick : IsFirst A.line.site A.stop (A.line.theta j) (A.line.probe j) := search _ _ _
  have := pick.lower
  have := A.threshold j
  have := A.space.facts
  rcases calm with close|⟨a,b,small,reach,low⟩
  · omega
  apply Nat.le_of_not_gt
  intro early
  exact A.vacant low (by omega) (by omega) liveProbe (pick.yes liveProbe)

theorem Approach.lands (calm : Approach A j c) (short : θ≤s.g)
    (ok : A.line.ordinary j<A.stop) :
    GSH.Sites.front s c θ≤A.line.ordinary j := by
  have pick : IsFirst A.line.site A.stop (A.line.probe j+5*s.δ)
    (A.line.ordinary j) := search _ _ _
  have := pick.lower
  have := calm.probe (by omega)
  have := A.space.large
  have := A.space.facts
  have := s.large
  unfold GSH.Sites.front
  omega

namespace HighOrigin
variable (h : HighOrigin P w y A n a b n₂ i)
include h

theorem compulsory_late (short : θ≤s.g) (live : A.line.next i<A.stop)
    (forced : A.line.post (A.line.next i)) :
    GSH.Sites.front s (K.coord w b) θ≤A.line.next i := by
  obtain ⟨j,hit,eq⟩ := (A.post _).mp forced
  obtain ⟨x,status,trim,entry,tail,out,right,_,atGap⟩ :=
    Tape.compulsory.exact hit A.syntax_ok A.space
  obtain ⟨U,act,e,st,_,_,_⟩ := Panel.at_out h.text out
  have active : U.frame.kind≠.passive := by
    rw [←st]
    exact (Kind.sides _).mpr (Or.inr right)
  have := A.space.facts
  have := A.space.room
  have := trim.isLt
  have := h.fit
  have := A.space.large
  have := A.space.long
  have := A.metric.steps_long h.site live
  unfold GSH.Sites.place at eq
  unfold locate at atGap
  unfold GSH.Sites.front
  rcases h.classify act active with earlier|later|central
  · have := (h.west act earlier).1
    omega
  · have := (h.east act active later).1
    have := U.geometry
    have wide : U.start+L≤U.stop := (U.installed (A:=A) rfl h.fit active).wide
    omega
  have := central.inside
  omega

theorem landing (short : θ≤s.g) (live : A.line.next i<A.stop) :
    A.Arrival i (K.coord w b) θ (A.line.next i) := by
  have old : i<A.line.bound := h.live
  apply A.high_start live
  · have := h.endAt
    have := A.space.facts
    unfold GSH.Sites.front
    omega
  by_cases normal : A.line.next i=A.line.ordinary i
  · rw [normal] at live ⊢
    exact h.approach.lands short live
  have forced : A.line.next i=A.line.force i := by
    rw [Line.next,ite_eq_left old] at normal ⊢
    omega
  apply h.compulsory_late short live
  rw [forced] at live ⊢
  exact (show IsFirst A.line.post A.stop (i+1) (A.line.force i) from search _ _ _).yes live

end HighOrigin
end
end GSH.Mixed.Geom
