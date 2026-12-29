module

public import GSH.Mixed.Contacts
public import GSH.Avoider.DFirst

@[expose] public section

/-!
Uniform target and the reduction from it to regular languages.
In particular all dependencies on contact, timing and geometry
are explicit hypotheses.
-/
set_option autoImplicit false
namespace GSH.Mixed
open GSH.Avoider GSH.Pay
open scoped Classical
noncomputable section

structure Laws {α M V : Type} (T : Action α M V) : Prop where
  associative : ∀ x y z, T.mul (T.mul x y) z=T.mul x (T.mul y z)
  right : ∀ x, T.mul x T.unit=x
  left : ∀ x, T.mul T.unit x=x
  comm : ∀ x y, T.plus x y=T.plus y x
  onto : Onto T

def Services {α M V : Type} (T : Action α M V) :=
  ∃ (I K S L R X : Type) (g : RawScale) (A : Raw α g)
    (J : Tests α V L R) (D : Reading α S K V R) (E : Engine I K S M V),
      D.Slope E T ∧ E.Valid T ∧ J.Supply A ∧ Input X J A D E T

def Offers :=
  ∀ {α M V : Type}, Nonempty α → Listed α → Listed M → Listed V →
    ∀ T : Action α M V, Laws T → Services T

variable {α M V : Type}

theorem Services.graph {T : Action α M V} (services : Services T) (laws : Laws T) :
    ∃ (R : Type) (n : Nat) (F : System α V R) (γ : Word α → V), F.Bounded n ∧
      ∀ x y w, F.graph x y w ↔ y=T.plus (T.act x (T.prod w)) (γ w) := by
  obtain ⟨I,K,S,L,R,X,g,A,J,D,E,slope,valid,supply,contact⟩ := services
  exact ⟨R,g.limit,assembly slope valid laws.onto supply contact⟩

theorem Offers.construct (available : Offers) (nonempty : Nonempty α) (ha : Listed α) :
    Construction α := by
  intro Q dec C l nd all
  have hq : Listed Q := ⟨l,all⟩
  let T := action C l nd all
  have laws : Laws T :=
    ⟨fun _ _ _ => rfl,fun _ => rfl,fun _ => rfl,plus_comm,plus_onto⟩
  obtain ⟨I,K,S,L,R,X,g,A,J,D,E,slope,valid,supply,contact⟩ :=
    available nonempty ha (hq.arrows hq C.start) (observers_listed hq) T laws
  exact ⟨R,_,_,_,certificate slope valid supply (contact.joint valid laws.onto)⟩

theorem Offers.bound (available : Offers) (ha : Listed α) (L : Lang α) (regular : Regular L) :
    AtMost 1 L := by
  by_cases nonempty : Nonempty α
  · exact uniform_bound ha (available.construct nonempty ha) L regular
  · exact no_alphabet ha nonempty L
end
end GSH.Mixed
