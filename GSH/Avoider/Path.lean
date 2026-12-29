module

public import GSH.Avoider.Seam

@[expose] public section

/-!
Full transfer of a receiving test. A censorship margin of L/10
after its designated restart protects all intervening decisions,
including the absence of a target and attempts that would jump
strictly past the restart.
-/
set_option autoImplicit false
namespace GSH.Avoider.Chart
open scoped Classical
noncomputable section
variable {α M V : Type} {d : Scale} {C F : Chart d M V}
  {T : Action α M V} {t b l z : Nat} {P Q U Y Z : Probe V}
  {past : Option (Prior M V)}

theorem drop_step (ne : P.pos<Q.pos) : C.Reach T P Q ↔ C.Reach T (C.leap T P) Q := by
  constructor
  · intro run
    cases run with
    | same => omega
    | more h => exact h
  exact fun tail => .more tail

theorem Valid.atMost (ok : C.Valid) (site : C.site P.pos) (lo : Q.pos≤P.pos) :
    C.Reach T P Q ↔ P=Q := by
  constructor
  · intro path
    exact ok.atSame site path (Nat.le_antisymm (ok.ordered_reach site path) lo)
  rintro rfl
  exact .same _

theorem Valid.leap_far (T : Action α M V) (ok : C.Valid) (site : C.site P.pos) :
    P.pos+d.G≤(C.leap T P).pos := by
  rcases C.alternatives T P with ⟨q,hit,eq⟩|⟨_,eq⟩
  · rw [eq]
    exact (ok.jumping site hit).2.2.2.1
  rw [eq]
  exact (ok.forward site).2.1

namespace Link
variable (h : Link C F t b l z)
include h

theorem reach {P : Probe V} (site : C.site P.pos) (start : l≤P.pos) (initial : P.pos≤z)
    (room : Q.pos+d.L/10≤z) :
    C.Reach T P Q ↔ F.Reach T (P.offset t) (Q.offset t) := by
  have known := (h.sites _ start (by omega)).mp site
  rcases Nat.lt_or_ge P.pos Q.pos with early|late
  · have sync := h.ordinary site start (by omega)
    have lifted : (P.offset t).pos<(Q.offset t).pos := Nat.add_lt_add_right early t
    have step := h.leap T sync (by omega) (by change P.pos+t+_≤_; omega)
    rw [drop_step early,drop_step lifted,←step]
    exact reach (h.small.leap_site T site)
      (by have := h.small.advances T site; omega) (by have := h.small.bounded T site; omega) room
  have lifted : (Q.offset t).pos≤(P.offset t).pos := Nat.add_le_add_right late t
  rw [h.small.atMost site late,h.full.atMost known lifted]
  exact ⟨fun eq => congrArg (fun p => Probe.offset p t) eq,Probe.offset_eq⟩
termination_by Q.pos-P.pos
decreasing_by have := h.small.advances T site; omega

theorem reach_first (a : Common C F t b l P U)
    (before : P.pos<Q.pos) (early : U.pos<Q.pos+t) (room : Q.pos+d.L/10≤z) :
    C.Reach T P Q ↔ F.Reach T U (Q.offset t) := by
  have step := h.leap T a (by omega) (by omega)
  have later : l≤(C.leap T P).pos := by
    have := h.small.leap_far T a.small
    have := h.small.tick _ a.small
    have := a.start
    have size : d.lead+2*d.H≤d.G := by unfold Scale.lead Scale.G; have := d.scale; omega
    omega
  rw [drop_step before,drop_step (show U.pos<(Q.offset t).pos from early),←step]
  exact h.reach (h.small.leap_site T a.small) later (by have := h.small.bounded T a.small; omega) room

theorem collect (a : Common C F t b l P U) (room : P.pos+d.L/10≤z)
    (hit : C.collect T P past Y) :
    F.collect T U past (Y.offset t) ∧ C.site Y.pos ∧ l≤Y.pos ∧ Y.pos≤z := by
  obtain ⟨r,q,eq,res,rfl⟩ := hit
  obtain ⟨pt,late,hi⟩ := h.small.residue a.small res
  have := a.start
  have := h.small.residual_late a.small res
  refine ⟨⟨r,q+t,eq,(h.residual a (by omega)).mp res,?_⟩,pt,
    by change l≤q; omega,by change q≤z; omega⟩
  exact h.settle T a pt late (by omega)

theorem collect_back (a : Common C F t b l P U) (far : U.pos+d.L/10≤z+t)
    (hit : F.collect T U past Z) :
    ∃ Y, C.collect T P past Y ∧ Z=Y.offset t := by
  obtain ⟨r,q,eq,res,rfl⟩ := hit
  obtain ⟨pt,late,hi⟩ := h.full.residue a.full res
  have := h.full.residual_late a.full res
  have := a.lower
  have same : q-t+t=q := by omega
  have early : q-t≤z := by omega
  have rc : C.residual P r (q-t) := (h.residual a early).mpr (by rwa [same])
  obtain ⟨spot,after,_⟩ := h.small.residue a.small rc
  exact ⟨_,⟨r,q-t,eq,rc,rfl⟩,by rw [h.settle T a spot after early,same]⟩

theorem resolve (a : Common C F t b l P U) (before : P.pos<Q.pos)
    (early : U.pos<Q.pos+t) (room : Q.pos+d.L/10≤z) :
    C.resolve T P past Q ↔ F.resolve T U past (Q.offset t) := by
  by_cases old : ∃ Y, C.collect T P past Y
  · obtain ⟨Y,yes⟩ := old
    obtain ⟨hit,site,lo,hi⟩ := h.collect a (by omega) yes
    rw [C.did_collect T yes,F.did_collect T hit]
    exact h.reach site lo hi room
  have absent : ∀ Y, ¬C.collect T P past Y := fun Y hit => old ⟨Y,hit⟩
  have cleared : ∀ Z, ¬F.collect T U past Z := by
    intro Z hit
    obtain ⟨Y,yes,_⟩ := h.collect_back a (by omega) hit
    exact absent _ yes
  rw [C.no_collect T absent,F.no_collect T cleared]
  exact h.reach_first a before early room
end Link
end
end GSH.Avoider.Chart
