module

public import GSH.Mixed.Service

@[expose] public section

/-!
Final reduction for one chronological service, with all
remaining tasks exposed as inputs. No a priori closure of
the generalized star-height hierarchy is assumed.
-/
set_option autoImplicit false
namespace GSH.Mixed.Hot
open GSH.Avoider GSH.Mixed.Cold
open scoped Classical
noncomputable section

variable {α M V : Type}

/-- Clock, assignment, segment programs and local tests. -/
structure Arguments (T : Action α M V) where
  D : Type
  P : Type
  U : Type
  I : Type
  K : Type
  J : Type
  L : Type
  E : Type
  A : Type
  scale : RawScale
  raw : Raw α scale
  ports : Geom.Control raw
  numbers : Meter ports
  queries : Inquiry (Geom.Symbol α M D scale.d) J V
  reader : queries.Reader
  extra : Interface reader P
  plan : Rules α M D P U I K V scale.d
  compare : Link plan T extra
  starts : Setting ports plan E
  tests : Tests α V L E
  setup : Prepared numbers T reader
  geometric : tests.Supply raw
  contacts : Literal A numbers compare starts tests

theorem Arguments.graph {T : Action α M V} (a : Arguments T) (laws : Laws T) :
    ∃ G : System α V a.E, ∃ γ : Word α → V, G.Bounded a.scale.limit ∧
      ∀ x y w, G.graph x y w ↔ y=T.plus (T.act x (T.prod w)) (γ w) :=
  Literal.graph a.contacts laws a.setup a.geometric

def Inputs :=
  ∀ {α M V : Type}, Nonempty α → Listed α → Listed M → Listed V →
    ∀ T : Action α M V, Laws T → Nonempty (Arguments T)

theorem Inputs.construct (available : Inputs) (nonempty : Nonempty α) (ha : Listed α) :
    Construction α := by
  intro Q dec C l nd all
  have hq : Listed Q := ⟨l,all⟩
  let T := action C l nd all
  have laws : Laws T :=
    ⟨fun _ _ _ => rfl,fun _ => rfl,fun _ => rfl,plus_comm,plus_onto⟩

  obtain ⟨a⟩ := available nonempty ha (hq.arrows hq C.start) (observers_listed hq) T laws
  exact ⟨a.E,_,_,_,certificate (a.starts.slope laws a.setup.stable) (a.plan.valid laws)
    a.geometric (Literal.sound a.contacts laws a.setup)⟩

theorem Inputs.bound (available : Inputs) (ha : Listed α) (L : Lang α) (regular : Regular L) :
    AtMost 1 L := by
  by_cases nonempty : Nonempty α
  · exact uniform_bound ha (available.construct nonempty ha) L regular
  · exact no_alphabet ha nonempty L
end
end GSH.Mixed.Hot
