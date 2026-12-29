module

public import GSH.Survivors.Port
public import GSH.Mixed.Geom.ReadFront
public import GSH.Mixed.Geom.TrialLow

@[expose] public section

/-! A support-dependent split of the actual raw projection. -/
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


structure Slice (K : Control R) (u : Word A) (F : Run A) where
  earlier : List (Run A)
  later : List (Run A)
  split : K.runs u=earlier++F::later

def place (K : Control R) (h : F.Yes R u (2*K.pre)) : Slice K u F :=
  let out := List.append_of_mem ((K.mem_runs u).mpr h)
  ⟨out.choose,out.choose_spec.choose,out.choose_spec.choose_spec⟩

namespace Slice
variable (a : Slice K u F)

def prior := K.next u .first a.earlier

theorem ready : F.Ready K u a.prior := by
  have yes := K.run_valid u
  rw [a.split] at yes
  exact yes.split.2.ready

def left (T : Action A M V) (y : Run A → Geom.Prior → D) :=
  K.before u T y .first a.earlier F

def right (T : Action A M V) (y : Run A → Geom.Prior → D) :=
  K.interval u T y (F.after K u a.prior) a.later u.length

def panel (T : Action A M V) (y : Run A → Geom.Prior → D) :
    Panel K u T (K.project u T y) where
  run := F
  prior := a.prior
  data := y F a.prior
  left := a.left T y
  rest := a.right T y
  ok := a.ready
  text := by rw [Control.project,a.split];exact K.panel_eq ..

theorem actual (T : Action A M V) (y : Run A → Geom.Prior → D) :
    (a.panel T y).Actual y := ⟨_,_,a.split,rfl,rfl,rfl,rfl⟩

theorem same (a' : Slice K v G) (fragment : Fragment R u v 0 b)
    (starts : F.lo=G.lo) (room : F.lo+g.base≤b)
    (T : Action A M V) (y : Run A → Geom.Prior → D) :
    a.prior=a'.prior ∧ a.left T y=a'.left T y := by
  have e := fragment.onset a.split a'.split starts room
    (show SameValues K u y y 0 b from fun _ _ _ _ _ => rfl) T
  exact ⟨e.2.1,e.2.2.1⟩

end Slice
end
end GSH.Fixture

