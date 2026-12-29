module

public import GSH.Mixed.Progress
public import GSH.Avoider.Push
public import GSH.Reduction

@[expose] public section

/-!
The factor language and the final observer reduction. Joint is
an intermediate semantic statement to be proved by the chronological
contact lemmas, not an axiom about the proposed tests.
-/
set_option autoImplicit false
namespace GSH.Mixed
open GSH.Avoider GSH.Pay
open scoped Classical
noncomputable section

variable {α I K S M V L R : Type} {g : RawScale} {A : Raw α g}
  {D : Reading α S K V R} {E : Engine I K S M V} {T : Action α M V}
  {J : Tests α V L R} {i : V ⊕ R} {u w z : Word α} {l : L} {r : R}

def Reading.Slope (D : Reading α S K V R) (E : Engine I K S M V) (T : Action α M V) :=
  ∀ w, E.remaining (D.root w).state=T.prod w

namespace Tests

def Joint (J : Tests α V L R) (A : Raw α g) (D : Reading α S K V R)
    (E : Engine I K S M V) (T : Action α M V) : Prop :=
  ∀ i l u z r w, 0<u.length → u.length ≤ g.limit →
    J.incoming i false u → J.left i l u → Iter A.pad z → J.received r w →
    E.answer T (D.start i (u++(z++w)))=E.answer T (D.birth r w)

theorem Joint.sound (agree : J.Joint A D E T) :
    (J.system g A D E T).Sound where
  close := fun _ _ _ ok => ok.2.2.2
  contact := by
    rintro i u z r w ⟨pos,bound,inc,l,left⟩ pads next
    exact agree i l u z r w pos bound inc left pads (interpret next)

end Tests

theorem Reading.Slope.affine (slope : D.Slope E T) (valid : E.Valid T)
    (x : V) (w : Word α) :
    Tests.value D E T (.inl x) w =
      T.plus (T.act x (T.prod w)) (Tests.value D E T (.inl T.zero) w) := by
  change E.result T (D.root w) x=T.plus _ (E.result T (D.root w) T.zero)
  rw [valid.affine_zero,slope]

theorem factorization (slope : D.Slope E T) (valid : E.Valid T)
    (supply : J.Supply A) (agree : J.Joint A D E T) :
    ∃ F : System α V R, ∃ γ : Word α → V,
      F.Bounded g.limit ∧
      ∀ x y w, F.graph x y w ↔ y=T.plus (T.act x (T.prod w)) (γ w) := by
  let F := J.system g A D E T
  refine ⟨F,Tests.value D E T (.inl T.zero),J.bounded g A D E T,?_⟩
  intro x y w
  rw [F.graph_iff agree.sound (supply.progress D E T)]
  change Tests.value D E T (.inl x) w=y ↔ _
  rw [slope.affine valid,eq_comm]

section DFA
variable {Q : Type} [DecidableEq Q] {C : Machine α Q}
  {J : Tests α (Obs Q) L R} {D : Reading α S K (Obs Q) R}
  {E : Engine I K S (Q → Q) (Obs Q)}
  {states : List Q} {nd : states.Nodup} {all : ∀ q, q ∈ states}

theorem certificate (slope : D.Slope E (action C states nd all))
    (valid : E.Valid (action C states nd all)) (supply : J.Supply A)
    (agree : J.Joint A D E (action C states nd all)) :
    Certificate C (J.system g A D E (action C states nd all)) states (J.along A) g.limit where
  projection := by
    intro w
    let op : Op Q := ⟨multiplier C w,Tests.value D E (action C states nd all) (.inl zero) w⟩
    exact ⟨[op],rfl,fun x => slope.affine valid x w⟩
  lengths := J.bounded g A D E (action C states nd all)
  localLaws := agree.sound
  coverage := supply.progress D E (action C states nd all)
end DFA

end
end GSH.Mixed
