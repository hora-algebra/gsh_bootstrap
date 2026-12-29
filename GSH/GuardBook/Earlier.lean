module

public import GSH.GuardBook.Orientation

@[expose] public section

/-!
At an earlier extra right the shift vector v₀ can change by a
small digit error. No agreement of the actual earlier tags is
assumed. The veto for a foreign candidate eliminates every
earlier disagreement. At a matching phase, success of the
native test forces the phase veto as well.
-/
set_option autoImplicit false
namespace GSH.GuardBook
noncomputable section
open Classical
variable {A P R I : Type} {x y z w u v h : Int}
variable {s : Scale} {i : I} {a : A} {p : P} {o : R}
open Pack
variable {m n : Key A P R I} {d l r : Vec (Place A P R I)}
abbrev Near := Mix.Carry.Close
variable {t : R} {g f : Vec (Place A P R I)}
variable {i' j : Name I} {u₀ v₀ L : Vec (Place A P R I)}
    {X : Key A P R I}


structure Earlier (s : Scale) (g u₀ v₀ l r : Vec (Place A P R I)) : Prop where
  existing : TrueSum s g l r
  translated : ∀ i, Near s.b (v₀ i) (u₀ i) s.r

namespace Earlier
variable (e : Earlier s g u₀ v₀ l r)
include e

theorem close (j) :
    Near s.b (r j+v₀ j+l j) (g j+u₀ j) (s.r+s.r) := by
  rw [show r j+v₀ j+l j=l j+r j+v₀ j by omega]
  exact (e.existing j).symm.add (e.translated j)

theorem address (native : X.native a) (positive : X.index=none) (live : X.Left s L)
    (signal : Foreign s a (diff (valSum g u₀) L) o) :
    ∀ f, Addresses.Vplus s.step s.r₂
      (panel (valSum r v₀) a f + panel l a f) := by
  intro f
  obtain ⟨b,q,h⟩ := signal.address f
  have z := Key.left_free live native positive f
  unfold panel at h z
  unfold diff valSum at h
  rw [z,Int.sub_zero] at h
  exact ⟨_,q,((e.close (.key a f)).trans h).mono (by
    unfold Scale.r₂;have := s.width;omega)⟩

theorem exposed (native : X.native a) (positive : X.index=none) (live : X.Left s L)
    (signal : Foreign s a (diff (valSum g u₀) L) o)
    (test : ¬Addresses.reject s.step s.r₂ (panel (valSum r v₀) a) j)
    (send : m.Left s l) :
    m.native a ∧ m.index=some j := by
  have z := e.address native positive live signal
  have ok : m.native a :=
    byContradiction (fun n => test (Addresses.ordinary (Key.left_foreign send n) z _))
  refine ⟨ok,?_⟩
  cases d : m.index with
  | none =>
    have e : ∀ f, Addresses.Vplus s.step s.r₂ (panel (valSum r v₀) a f) := by
      intro f
      have h := z f
      rwa [Key.left_free send ok d,Int.add_zero] at h
    exact False.elim (test (Addresses.positive e _))
  | some k =>
    apply congrArg some
    refine Addresses.inner ?_ test
    intro f
    have h := z f
    rwa [Key.left_owner send ok d] at h

theorem phase (atX : X.atPhase a p) (shift : X.knob=none) (live : X.Left s L)
    (signal : Native s a p (diff (valSum g u₀) L))
    (send : m.Left s l) (actual : m.atPhase a p) (same : m.knob=none) :
    Near s.b (valSum r v₀ (.check a p)) 0 s.r₂ := by
  have u := signal.aligned
  unfold diff valSum at u
  rw [Key.left_phase live atX shift,Int.sub_zero] at u
  have w := e.close (.check a p)
  rw [Key.left_phase send actual same,Int.add_zero] at w
  exact (w.trans u).mono (by unfold Scale.r₂;have := s.width;omega)

end Earlier
end
end GSH.GuardBook

