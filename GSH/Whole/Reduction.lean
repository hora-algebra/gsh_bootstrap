module

public import GSH.Whole.Menu
public import GSH.Mixed.Target

@[expose] public section

set_option autoImplicit false
namespace GSH.Whole
open GSH.Avoider GSH.Pay GSH.Mixed GSH.Mixed.Trial
open scoped Classical
noncomputable section

variable {A V I K S N M : Type} {g : RawScale} {R : Raw A g}
    {w u z : Word A} {a : Region}
    {T : Action A M V} {E : Engine N K S M V}
    {root : Word A → Cursor K S}

/-- The two independent local obligations. All answers in a test are
read starting at the original beginning. -/
def Rooted (T : Action A M V) : Prop :=
  ∃ (I S K N : Type) (g : RawScale) (R : Raw A g) (U : Menu A V I)
    (root : Word A → Cursor K S) (E : Engine N K S M V),
    (∀ w, E.remaining (root w).state=T.prod w) ∧ E.Valid T ∧
      U.Available R ∧ U.Joins R root E T

theorem Rooted.graph (yes : Rooted T) :
    ∃ (I : Type) (n : Nat) (F : System A V I) (γ : Word A → V), F.Bounded n ∧
      ∀ x y w, F.graph x y w ↔ y=T.plus (T.act x (T.prod w)) (γ w) := by
  obtain ⟨I,S,K,N,g,R,U,root,E,slope,valid,ready,joined⟩ := yes
  exact ⟨I,g.limit,(U.supply ready).graph (D:=U.reading root) slope valid
    (Trial.Consistent.joint (Menu.joint joined))⟩

def Universal : Prop :=
  ∀ {A M V : Type}, Nonempty A → Listed A → Listed M → Listed V →
    ∀ T : Action A M V, Laws T → Rooted T

theorem Universal.construct (all₀ : Universal) (nonempty : Nonempty A) (ha : Listed A) :
    Construction A := by
  intro Q dec C l nd all
  have hq : Listed Q := ⟨l,all⟩
  let T := action C l nd all
  have laws : Laws T :=
    ⟨fun _ _ _ => rfl,fun _ => rfl,fun _ => rfl,plus_comm,plus_onto⟩
  obtain ⟨I,S,K,N,g,R,U,root,E,slope,valid,ready,joined⟩ :=
    all₀ nonempty ha (hq.arrows hq C.start) (observers_listed hq) T laws
  let D := U.reading root
  have sl : D.Slope E T := slope
  let sel := U.supply ready
  have ag : U.book.tests.Joint R D E T := (Trial.Consistent.joint (Menu.joint joined))
  refine ⟨I,U.book.tests.system g R D E T,sel.along,g.limit,?_,U.book.tests.bounded ..,
    ag.sound,sel.progress D E T⟩
  intro w
  let op : Op Q := ⟨multiplier C w,Tests.value D E T (.inl zero) w⟩
  exact ⟨[op],rfl,fun x => sl.affine valid x w⟩

theorem Universal.bound (yes : Universal) (ha : Listed A) (L : Lang A) (regular : Regular L) :
    AtMost 1 L := by
  by_cases nonempty : Nonempty A
  · exact uniform_bound ha (yes.construct nonempty ha) L regular
  exact no_alphabet ha nonempty L

end
end GSH.Whole
