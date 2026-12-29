module

public import GSH.Mixed.Geom.NaturalEnd

@[expose] public section

/-! A hidden completed interval whose raw natural end is
retained produces exactly the ordinary alignment. A visible
compulsory bit can still be missing only at the first entry. -/
set_option autoImplicit false
namespace GSH.Mixed.Geom
open GSH.Avoider GSH.Recall
open scoped Classical
noncomputable section

variable {α M V D D' : Type} {L : Nat} {g : RawScale} {T : Action α M V}
  {R : Raw α g} {s : GSH.Sites.Scale} {C : Code α M}
  {A : Timeline T R s C L D} {B : Timeline T R s C L D'}
  {a b k x y z i n t u : Nat} {P : Tiling s} {o o' : Int}

open Tape
variable {w : Word α} {F : Run α} {j : Fin (3*g.d+1)} {v : Tape α M D g.d}

theorem natural_cover (phase : OffsetCovariant R)
    (hit : broken T R s A.text (a+i)) (U : Port A.text (a+i))
    (look : NaturalEnd A F w U.x U.j U.rest)
    (early : U.forced → ∀ (l : Tape α M D g.d) (f : Frame α M D g.d),
      Installed A l f U.rest → headAt l+1 ≤ a+180*s.R) :
    Covered A a i U := by
  have := look.bounds
  have := U.lower
  have := U.upper
  have eq := hit.separate look.broken A.space (by omega) (by omega)
  constructor
  · have off := congrArg (fun z => ordinaryOffset R A.observed z (100*s.R)) eq
    rw [off,look.ordinary phase]
    unfold Port.place
    rw [Nat.min_eq_left look.delayFull]
    exact eq.symm
  · intro forced
    obtain ⟨l,f,inst,ex,_,_,_⟩ := Timeline.installed_at (A:=A) U.read U.active
    have endAt : A.ends.br (atCenter l f U.rest)=a+i := by
      have whereAt := inst.full
      have b : broken T R s A.text (A.ends.br (atCenter l f U.rest)) :=
        (Tape.center.br inst.center).1
      exact b.separate hit A.space (by omega) (by omega)
    refine ⟨headAt l+1,early forced _ _ inst,?_⟩
    rw [←endAt]
    exact inst.low

def Reported (A : Timeline T R s C L D) (B : Timeline T R s C L D')
    (a b i : Nat) (U : Port A.text (a+i)) : Prop :=
  ∃ V' : Port B.text (b+i), U.place+b=V'.place+a ∧ (U.forced ↔ V'.forced)

def Intact (A : Timeline T R s C L D) (a i : Nat) (U : Port A.text (a+i)) : Prop :=
  (∃ F w, NaturalEnd A F w U.x U.j U.rest) ∧
    (U.forced → ∀ (l : Tape α M D g.d) (f : Frame α M D g.d),
      Installed A l f U.rest → headAt l+1 ≤ a+180*s.R)

def Recognizes (A : Timeline T R s C L D) (B : Timeline T R s C L D') (a b : Nat) : Prop :=
  ∀ i, 110*s.R ≤ i → broken T R s A.text (a+i) → ∀ U : Port A.text (a+i),
    Reported A B a b i U ∨ Intact A a i U

theorem Recognizes.answers (recognition : Recognizes A B a b)
    (phase : OffsetCovariant R) (late : 110*s.R ≤ i) (hit : broken T R s A.text (a+i)) :
    Answers A B a b i := by
  intro U
  rcases recognition i late hit U with observed|⟨⟨F,w,look⟩,early⟩
  · exact Or.inl observed
  · exact Or.inr (natural_cover phase hit U look early)

theorem Parallel.receiver (parallel : Parallel A B a b) (phase : OffsetCovariant R)
    (left : Recognizes A B a b) (right : Recognizes B A b a) : Shield A B a b :=
  ⟨parallel,fun _ => left.answers phase,fun _ => right.answers phase⟩

end
end GSH.Mixed.Geom
