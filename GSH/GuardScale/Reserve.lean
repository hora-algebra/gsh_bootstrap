module

public import GSH.GuardScale.Known
public import GSH.CountSignal.Lists

@[expose] public section

/-!
Preparation of the veto-safe angular request. The whole list of
phase and outer choices is fixed before requesting the angular
pair. Among inner indices at most 82 concrete names are lost.
-/
set_option autoImplicit false
namespace GSH.GuardScale
noncomputable section
open Classical GuardBook Pack Pinning
variable {A P R E L : Type} {w : Schema A P R} {n k : Nat} {τ : Int}
    {G : Config E n τ} {B : Assembly G L k}

namespace Binding
variable (H : Binding G w) (B : Assembly G L k)
    {x y z α β a b : Int} {t : B.T}
variable {u v : B.W.P.Arm} {l r l' r' : Field B A P R}
variable {q q' : B.F.Tag}

variable {A₀ : A} {p : P} {m : R} {d : Int} {Δ : Int → Prop}

def badPhase (z : Int) (Δ : Int → Prop) (A₀ : A) (p : P) (j : Fin 20) :=
  ∃ d, Δ d ∧ phaseLost w.toScale A₀ p (H.mixed B z d) j

def badName (z : Int) (Δ : Int → Prop) (A₀ : A) (j : Name B.first.T) :=
  ∃ d, Δ d ∧ nameLost w.toScale A₀ (H.mixed B z d) j

theorem badFew (z : Int) (small : Mix.Small Δ 2) (A₀ : A) (p : P) :
    Mix.Small (H.badPhase B z Δ A₀ p) 2 ∧
    Mix.Small (H.badName B z Δ A₀) 82 := by
  have few := small.image (H.W B).digits
  exact ⟨(phase_cost w.toScale A₀ p ((H.W B).digits z) few).implies
    (by rintro j ⟨i,q,e⟩;exact ⟨_,⟨i,q,rfl⟩,e⟩),
    (name_cost w.toScale A₀ ((H.W B).digits z) few).implies
    (by rintro j ⟨i,q,e⟩;exact ⟨_,⟨i,q,rfl⟩,e⟩)⟩

structure Reserve (z : Int) (Δ : Int → Prop) (A₀ : A) (p : P) where
  knob : Fin 20
  index : Fin 1000
  phase : ¬H.badPhase B z Δ A₀ p knob
  outer : ¬H.badName B z Δ A₀ (.inr index)
  inner : Mix.Small (fun i => H.badName B z Δ A₀ (.inl i)) 82

theorem reserve (z : Int) (small : Mix.Small Δ 2) (A₀ : A) (p : P) :
    Nonempty (H.Reserve B z Δ A₀ p) := by
  obtain ⟨a,b⟩ := H.badFew B z small A₀ p
  obtain ⟨j,u⟩ := CountClock.small_avoid a (by decide)
  have t : Mix.Small (fun j => H.badName B z Δ A₀ (.inr j)) 82 :=
    b.inverse Sum.inr (fun _ e => e) (fun _ _ _ _ e => Sum.inr.inj e)
  obtain ⟨f,v⟩ := CountClock.small_avoid t (by decide)
  exact ⟨⟨j,f,u,v,b.inverse Sum.inl (fun _ h => h) (fun _ _ _ _ e => Sum.inl.inj e)⟩⟩

variable {B H}

theorem allows_name {z : Int} {j : Name B.first.T}
    (u : H.West B q x l) (v : H.East B q y r) (sum : x+y=z)
    (actual : (H.key B q.1).native A₀)
    (tag : (H.key B q.1).index=some j)
    (ok : ¬H.badName B z Δ A₀ j)
    (e : Δ d) : H.foreignOK B q A₀ r d := by
  intro i vi hit
  have h := name_necessary u.key actual vi ((together u v).trans
    (congrArg (H.W B).digits sum)) hit
  rw [Option.some.inj (vi.symm.trans tag)] at h
  exact ok ⟨d,e,h⟩

theorem allows_phase {z : Int} {j : Fin 20}
    (u : H.West B q x l) (v : H.East B q y r) (sum : x+y=z)
    (actual : (H.key B q.1).atPhase A₀ p)
    (tag : (H.key B q.1).knob=some j)
    (ok : ¬H.badPhase B z Δ A₀ p j)
    (e : Δ d) : H.phaseOK B A₀ p r d := by
  intro hit
  exact ok ⟨d,e,phase_necessary u.key actual tag ((together u v).trans
    (congrArg (H.W B).digits sum)) hit⟩

end Binding
end
end GSH.GuardScale

