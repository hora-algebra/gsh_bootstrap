module

public import GSH.Compare.Claim

@[expose] public section

/-!
The pre-core choices are made before selecting a concrete name.
After the choice the remaining cells can be split independently.
-/
set_option autoImplicit false
namespace GSH.Compare
noncomputable section
open Classical
variable {D E G T : Type} {d f : D} {e h : E} {g k : G} {i j : T}

namespace Book
variable {a : Book D E G T} {x y z : Word D E G T} {r : Report D E G}

open Pack

def ok (a : Book D E G T) (z : Word D E G T) := ∀ s, Digit (a.radix s) (z s)

structure Selected (a : Book D E G T) (u : Letter D E G) (r : Report D E G)
    (z : Word D E G T) (c : Card D E G) : Prop extends a.Verified u r z c where
  lhs : ∀ v, (pair v u).L (c.left v).val
  rhs : ∀ v, (pair v u).R (c.right v).val
  topL : roofL a z=c.topLeft
  topR : roofR a z=c.topRight

theorem select (ok : a.ok z) (u : Letter D E G) (r : Report D E G) :
    ∃ c, a.Selected u r z c := by
  have d (v : Recipe D E G) : Digit B (first z v) := ok (.base v)
  have p (v : Recipe D E G) := (pair v u).full (d v)
  let L (v : Recipe D E G) : Bounded B :=
    ⟨(p v).choose,(pair v u).lb (p v).choose_spec.choose_spec.1⟩
  let R (v : Recipe D E G) : Bounded B :=
    ⟨(p v).choose_spec.choose,(pair v u).rb (p v).choose_spec.choose_spec.2.1⟩
  let c : Card D E G := ⟨L,R,a.flag r z,roofL a z,roofR a z⟩
  have primary : first z=c.total := funext fun v => (p v).choose_spec.choose_spec.2.2.symm
  refine ⟨c,⟨primary,rfl,?_⟩,fun v => (p v).choose_spec.choose_spec.1,
    fun v => (p v).choose_spec.choose_spec.2.1,rfl,rfl⟩
  intro _
  rw [top,primary]
  rfl

variable {c : Card D E G}

theorem Selected.pairing (p : a.Selected (a.tag i) r z c) (good : a.ok z)
    (s : Slot D E G T) :
    ∃ u v, (a.rule i s).L u ∧ (a.rule i s).R v ∧ u+v=z s ∧
      ∀ h, s=.base h → u=(c.left h).val ∧ v=(c.right h).val := by
  cases s with
  | base t =>
    refine ⟨(c.left t).val,(c.right t).val,p.lhs t,p.rhs t,
      congrFun p.primary.symm t,?_⟩
    rintro _ e;cases e;exact ⟨rfl,rfl⟩
  | west | east | home | flip | void =>
    obtain ⟨u,v,l,w,e⟩ := (a.rule i _).full (good _)
    exact ⟨u,v,l,w,e,by intro j e;cases e⟩

def Realized (a : Book D E G T) (i : T) (z : Word D E G T) (c : Card D E G)
    (x y : Word D E G T) :=
  a.L i x ∧ a.Q i y ∧ valSum x y=z ∧
    (∀ v, first x v=(c.left v).val) ∧ (∀ v, first y v=(c.right v).val)

theorem Selected.supply (p : a.Selected (a.tag i) r z c) (good : a.ok z) :
    ∃ x y, a.Realized i z c x y := by
  have b := p.pairing good
  exact ⟨fun s => (b s).choose,fun s => (b s).choose_spec.choose,
    fun s => (b s).choose_spec.choose_spec.1,
    fun s => (b s).choose_spec.choose_spec.2.1,
    funext fun s => (b s).choose_spec.choose_spec.2.2.1,
    fun v => ((b (.base v)).choose_spec.choose_spec.2.2.2 v rfl).1,
    fun v => ((b (.base v)).choose_spec.choose_spec.2.2.2 v rfl).2⟩
end Book
end
end GSH.Compare

