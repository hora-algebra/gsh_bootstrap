module

public import GSH.Survivors.Future

@[expose] public section

/-! The entire projected suffix, including later control resets. -/
set_option autoImplicit false
namespace GSH.Fixture
noncomputable section
open Mixed Mixed.Geom Avoider

variable {A M V D : Type} {g : RawScale} {R : Raw A g} {K : Control R}
    {a b i j d : Nat} {F G H : Run A} {u v : Word A} {p q : Geom.Prior}
    {T : Action A M V}
    {l r l' r' : List (Run A)}
    {t t' : Geom.Tape A M D g.d}
    {y y' : Run A → Geom.Prior → D}
    {U : Panel K u T t} {V₁ : Panel K v T t'}


namespace AlignedTail

theorem rest (h : AlignedTail K u v a b U.run V₁.run)
    (first : U.Actual y) (second : V₁.Actual y')
    (copy : Copies K u v a b y y') (eq : U.date+b=V₁.date+a) :
    U.rest=V₁.rest := by
  obtain ⟨_,_,x⟩ := first
  obtain ⟨_,_,z⟩ := second
  rw [x.following,z.following]
  apply (h.matching x.split z.split).text h.slide copy (h.previous eq) x.rest
  change a≤U.run.output K u U.prior
  have := U.ok.port_trims
  have := h.past
  omega

theorem full_rest (h : AlignedTail K u v a b U.run V₁.run)
    (first : U.Actual y) (second : V₁.Actual y')
    (copy : Copies K u v a b y y') (eq : U.date+b=V₁.date+a)
    (central : y U.run U.prior=y' V₁.run V₁.prior) :
    U.data=V₁.data ∧ U.rest=V₁.rest := by
  refine ⟨?_,h.rest first second copy eq⟩
  obtain ⟨_,_,x⟩ := first
  obtain ⟨_,_,z⟩ := second
  rw [x.recorded,z.recorded,central]

end AlignedTail
end
end GSH.Fixture

