module

public import GSH.Stitch.Phase

@[expose] public section

/-!
A mathematical right report prescribes the physical copy
displacement. A fully exposed low receiver has enough of
the short-end preview to certify this displacement on all
contacts, including unlike high-left contacts.
-/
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


theorem room (w : G.Ready K v q) :
    (displacement K G v q).val≤G.count R-G.short R v := by
  rw [displacement_eq w]
  exact Nat.sub_le_sub_left w.good.v_bounds.1 _

variable (h : AlignedTail K u v a b F G)
include h

theorem retain (x : F.Ready K u p) (y : G.Ready K v q)
    (flag : (K.kind (F.count R)).right)
    (trim : K.trim (F.count R)=(displacement K G v q).val) :
    displacement K F u p=displacement K G v q := by
  have bound := room y
  rw [←h.short] at bound
  have check : (K.kind (F.plan K u p).n).right ∧
      K.trim (F.plan K u p).n≤(F.plan K u p).n-(F.plan K u p).w :=
    ⟨flag,trim.symm ▸ bound⟩
  apply Fin.ext
  rw [displacement_eq x,Plan.v,ite_eq_left check]
  change F.count R-(F.count R-K.trim (F.count R))=_
  omega

theorem shift (x : F.Ready K u p) (y : G.Ready K v q)
    (same : displacement K F u p=displacement K G v q) :
    F.output K u p+b=G.output K v q+a := by
  have e := displacement_position x
  rw [same,h.pair.period] at e
  have := displacement_position y
  have := h.stop
  omega

end AlignedTail
end
end GSH.Fixture

