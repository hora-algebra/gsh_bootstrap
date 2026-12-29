module

public import GSH.Mixed.Geom.Introductions

@[expose] public section

/-! Starting an index from a U slot and identifying exactly
the possible suppressed endpoint of an angular trial. -/
set_option autoImplicit false
namespace GSH.Mixed.Geom
open GSH.Avoider GSH.Recall
open Tape
open scoped Classical
noncomputable section
variable {α M V D : Type} {L : Nat} {g : RawScale} {T : Action α M V}
  {R : Raw α g} {s : GSH.Sites.Scale} {C : Code α M}
  {A B : Timeline T R s C L D} {x b c z i p q o m n θ r : Nat}
  {u v : Tape α M D g.d} {f : Frame α M D g.d}

namespace Installed
variable (h : Installed A u f v)
include h

theorem first_slot (openAt : slot s u f < A.stop) (bit : θ ≤ s.g)
    (left : headAt u+1 ≤ c+300*s.R) (right : c ≤ endAt u f+3*g.d) :
    slot s u f < A.offer c θ ∧ GSH.Sites.front s c θ ≤ slot s u f+105*s.δ := by
  have g₁ := h.geometry
  have := center_bounds u f v
  have := A.space.align
  exact A.ends.low_slot A.signals A.space.large h.center h.low openAt
    (by omega) left (by omega) bit

theorem slot_start (openAt : slot s u f < A.stop) (bit : θ ≤ s.g)
    (left : headAt u+1 ≤ c+300*s.R) (right : c ≤ endAt u f+3*g.d)
    (legal : o < A.stop → A.line.site o)
    (origin : A.cost o ≤ A.cost (slot s u f)+100*s.δ)
    (live : A.line.startAt o (A.offer c θ) < A.stop) :
    let x := A.line.startAt o (A.offer c θ)
    A.Arrival (slot s u f) c θ x ∧ A.line.Based o x ∧
      A.line.label o x ≤ A.line.label o (slot s u f)+50 := by
  obtain ⟨before,soon⟩ := h.first_slot openAt bit left right
  obtain ⟨visible,based,_,time,steps⟩ :=
    Line.low_start A.metric legal origin before soon live
  exact ⟨⟨before,visible,time⟩,based,steps⟩

theorem header (left : headAt u+1+s.δ+10*s.R ≤ x)
    (included : A.line.pick x ≤ post s u f v)
    (live : post s u f v < A.stop) : A.line.pick x = post s u f v :=
  A.ends.header A.signals h.center h.low left included live

theorem header_offer (left : headAt u+1 ≤ c+300*s.R)
    (included : A.offer c θ ≤ post s u f v)
    (live : post s u f v < A.stop) : A.offer c θ = post s u f v :=
  h.header (by unfold GSH.Sites.front; omega) included live

end Installed

namespace Timeline

theorem installed_at {k : Kind} {j : Fin (3*g.d+1)} {y : D}
    (out : Finished A.text x k j y v) (active : k ≠ .passive) :
    ∃ u f, Installed A u f v ∧ x=endAt u f ∧ k=f.kind ∧ j=f.endTrim ∧ y=f.payload := by
  obtain ⟨z⟩ := out.display A.syntax_ok
  refine ⟨z.pre,z.frame,⟨z.eq,z.kind ▸ active,z.valid⟩,?_,z.kind,z.trim,z.data⟩
  have eq := z.place
  unfold width at eq
  unfold endAt headAt
  omega

theorem required_origin (compulsory : A.chart.compulsory c) :
    ∃ u f v, Installed A u f v ∧ f.kind.right ∧ f.kind.hard=false ∧ c=atCenter u f v := by
  obtain ⟨x,k,j,y,v,out,right,soft,e⟩ :=
    Tape.compulsory.exact compulsory A.syntax_ok A.space
  obtain ⟨u,f,h,rfl,rfl,rfl,rfl⟩ := installed_at out ((Kind.sides k).mpr (Or.inr right))
  exact ⟨u,f,v,h,right,soft,e⟩

theorem suppressed_origin (sup : GSH.Sites.Suppress A.ends r x) :
    ∃ u f v, Installed A u f v ∧ f.kind.right ∧ f.kind.hard=false ∧
      endAt u f ≤ r ∧ r ≤ endAt u f+10*g.d ∧ Geom.post s u f v=x := by
  obtain ⟨c,forced,_,b,eq⟩ := sup
  obtain ⟨u,f,v,h,right,soft,rfl⟩ := required_origin (A:=A) forced
  have first := h.full
  rw [b] at first
  exact ⟨u,f,v,h,right,soft,first.1,first.2.1,eq⟩

theorem allowed (clear : ∀ u f v, Installed A u f v → f.kind.right → f.kind.hard=false →
    endAt u f ≤ r+20*g.d → r ≤ endAt u f+20*g.d → False) :
    ¬ GSH.Sites.Suppress A.ends r x := by
  intro sup
  obtain ⟨u,f,v,h,right,soft,l,t,_⟩ := suppressed_origin sup
  exact clear u f v h right soft (by omega) (by omega)

end Timeline
end
end GSH.Mixed.Geom
