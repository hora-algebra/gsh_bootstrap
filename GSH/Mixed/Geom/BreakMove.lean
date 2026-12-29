module

public import GSH.Mixed.Geom.TapePast

@[expose] public section

/-! Transport a true periodic break through a shared local
window. Indexing observations backwards avoids referring to an
absolute origin in the receiving segment. -/
set_option autoImplicit false
namespace GSH.Mixed.Geom
open scoped Classical
noncomputable section

variable {α M : Type} {g : RawScale} {R : Raw α g} {s : GSH.Sites.Scale}
  {f h : Nat → Decorated α M} {b c n : Nat}

def Back (f : Nat → Decorated α M) (b : Nat) (h : Nat → Decorated α M) (c n : Nat) : Prop :=
  ∀ i, i≤n → f (b-i) = h (c-i)

namespace Back

theorem symm (a : Back f b h c n) : Back h c f b n := fun i le => (a i le).symm

theorem window (a : Back f b h c n) (l : n≤b) (r : n≤c) :
    ∀ i, i<n → f (b-n+i)=h (c-n+i) := by
  intro i hi
  have := a (n-i) (by omega)
  rw [show b-(n-i)=b-n+i by omega,show c-(n-i)=c-n+i by omega] at this
  exact this

theorem here (a : Back f b h c (100*s.R)) (l : Here s f b)
    (r : 100*s.R ≤ c) : Here s h c := by
  obtain ⟨p,pos,small,per,fail⟩ := l.gap.last
  have := s.large
  have := l.gap.wide
  have atC : f b = h c := a 0 (Nat.zero_le _)
  refine ⟨⟨r,p,pos,small,?_,?_⟩,?_⟩
  · intro i lo hi
    have w := a (c-i) (by omega)
    have z := a (c-(i+p)) (by omega)
    rw [show c-(c-i)=i by omega] at w
    rw [show c-(c-(i+p))=i+p by omega,
      show b-(c-(i+p))=b-(c-i)+p by omega] at z
    rw [←w,←z,per _ (by omega) (by omega)]
  · rw [←atC,←a p (by omega)]
    exact fail
  · intro i lo hi
    have w := a (c-i) (by omega)
    rw [show c-(c-i)=i by omega] at w
    rw [←w]
    exact l.clean _ (by omega) (by omega)

theorem ordinary (a : Back f b h c (100*s.R)) (l : Here s f b)
    (r : 100*s.R ≤ c) (align : s.g=g.d+1) :
    ordinaryOffset R f b (100*s.R) = ordinaryOffset R h c (100*s.R) := by
  obtain ⟨q,z,view⟩ := l.view align
  have := s.large
  exact ordinary_agree view (by omega) (a.window l.gap.wide r)

end Back
end
end GSH.Mixed.Geom
