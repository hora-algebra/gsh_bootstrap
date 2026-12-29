module

public import GSH.GuardScale.Tests

@[expose] public section

/-!
An inner agreement need only compare the guard on one native
necklace. A consistent change of the hidden summand preserves
the answer for every proposed terminal, including a proposal
that fails one of the guard conditions.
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

variable {A₀ : A} {p : P} {m : R} {d : Int} {b₀ : Field B A P R}

def sees (A₀ : A) (g h : Field B A P R) :=
  (∀ i, g (.inl i)=h (.inl i)) ∧ (∀ f, panel g A₀ f=panel h A₀ f)

variable {B H}

theorem knows (v : H.West B q x l) (u : H.West B q a l')
    (h : H.East B q y r) (yes : (H.key B q.1).native A₀)
    (d : Int) (b₀ : Field B A P R) :
    sees B A₀ (H.seen B (x+y) d b₀) (H.seen B (a+y) d b₀) := by
  have e := v.native u yes
  unfold seen mixed
  rw [←together v h,←together u h]
  constructor
  · intro i
    unfold diff valSum
    rw [e.1 i]
  · intro f
    have s : l (.key A₀ f)=l' (.key A₀ f) := e.2 f
    unfold panel diff valSum
    rw [s]

theorem sees.flip {g h : Field B A P R} (e : sees B A₀ g h) : sees B A₀ h g :=
  ⟨fun j => (e.1 j).symm,fun j => (e.2 j).symm⟩

theorem sees.foreign {g h : Field B A P R} (e : sees B A₀ g h) (s : Scale)
    (v : Foreign s A₀ g m) : Foreign s A₀ h m := by
  refine ⟨?_,?_,?_,?_⟩
  · unfold Place.turn
    rw [←e.1];exact v.turn
  · intro t
    unfold Place.compare
    rw [←e.1];exact v.first _
  · intro t a
    unfold Place.compare
    rw [←e.1];exact v.second _ a
  · intro f
    rw [←e.2];exact v.address _

theorem sees.native {g h : Field B A P R} (e : sees B A₀ g h) (s : Scale)
    (v : Native s A₀ p g) : Native s A₀ p h := by
  constructor
  · unfold Place.turn
    rw [←e.1];exact v.turn
  · unfold Place.check
    rw [←e.1];exact v.aligned

theorem sees.answers {g h : Field B A P R} (e : sees B A₀ g h) (s : Scale) :
    (∀ o, Foreign s A₀ g o ↔ Foreign s A₀ h o) ∧
    (∀ i, Native s A₀ i g ↔ Native s A₀ i h) :=
  ⟨fun _ => ⟨e.foreign s,e.flip.foreign s⟩,fun _ => ⟨e.native s,e.flip.native s⟩⟩

end Binding
end
end GSH.GuardScale

