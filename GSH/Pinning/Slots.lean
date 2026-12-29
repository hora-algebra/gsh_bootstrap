module

public import GSH.Pinning.Difference

@[expose] public section

/-!
Choose the field for each ordered pair before inspecting the
actual scalar. Using every ordered pair costs at most the square
of the list bound. Comparison at the entire selected list gives
a direct uniqueness statement.
-/
set_option autoImplicit false
namespace GSH.Pinning
open Scaled Physical Stages FineSignal Coarse Ordinary
open scoped Classical
variable {s m c : Nat} {E : Fin s → Type} {U : Demand s} {δ : Int}
    {G : Multiple.Dispatch E U δ m c} (D : Place G)

noncomputable def key (u v : Int) :=
  if e : u≠v then (separate D e).choose else none

theorem key_diff {u v : Int} (e : u≠v) : field D u (key D u v)≠field D v (key D u v) := by
  rw [key,dite_eq_left e]
  exact (separate D e).choose_spec

def slot (p : Int → Prop) (i : Option (Pos G.part)) :=
  ∃ u v, p u ∧ p v ∧ key D u v=i

theorem slots {p : Int → Prop} {a : Nat} (h : Mix.Small p a) :
    Mix.Small (slot D p) (a*a) := by
  have d := h.bind (r:=fun u i => ∃ v, p v ∧ key D u v=i)
    (fun u _ => h.image (key D u))
  apply d.implies
  rintro i ⟨u,v,g,z,e⟩
  exact ⟨u,g,v,z,e⟩

theorem fields {p : Int → Prop} {a : Nat} (h : Mix.Small p a) :
    ∃ js : List (Pos G.part), js.length≤a*a ∧
      ∀ i, slot D p (some i) → i∈js :=
  (slots D h).inverse (r:=fun i => slot D p (some i)) some
    (fun _ h => h) (fun _ _ _ _ e => Option.some.inj e)

def passes (p : Int → Prop) (z u : Int) :=
  p u ∧ ∀ i, slot D p i → field D u i=field D z i

theorem one (p : Int → Prop) (z : Int) : Mix.Small (passes D p z) 1 := by
  apply Mix.Small.unique
  intro u v a b
  apply Classical.byContradiction
  intro ne
  have w : slot D p (key D u v) := ⟨u,v,a.1,b.1,rfl⟩
  exact key_diff D ne ((a.2 _ w).trans (b.2 _ w).symm)

theorem truePass {p : Int → Prop} {z : Int} (a : p z) : passes D p z z :=
  ⟨a,fun _ _ => rfl⟩

theorem equiv {p : Int → Prop} {z z' : Int}
    (same : ∀ i, slot D p i → field D z i=field D z' i) :
    passes D p z=passes D p z' := by
  funext u
  apply propext
  exact ⟨fun h => ⟨h.1,fun i n => (h.2 i n).trans (same i n)⟩,
    fun h => ⟨h.1,fun i n => (h.2 i n).trans (same i n).symm⟩⟩

end GSH.Pinning

