module

public import GSH.Service.Second

@[expose] public section

/-!
A partial observation transported from an earlier letter gap.
The auxiliary name can itself index several possible products
or claims. Only one earlier position may actually supply a name.
-/
set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Geom.Tape Avoider Dispatch PacketSpec
open scoped Classical
noncomputable section
variable {A M V H Y E : Type} {T : Action A M V} {p : Param}
    {s : GSH.Sites.Scale} {g : RawScale} {R : Raw A g}
    {C : Code A M} {L : Nat}
    {K : Dispatch.Service T p} {P : Pinning.Config E K.n K.τ}
variable (F : Almanac T R s C L Y) (S : Station K P)

namespace Earlier
variable {J : Type} {d i j : Nat} {t : Tape A M Y d}

def one (p : J → Prop) (v : J → V) :=
  if h : ∃ a, p a then some (v h.choose) else none

def observe (p : Tape A M Y d → Nat → Nat → J → Prop)
    (v : Tape A M Y d → Nat → Nat → J → V) (t : Tape A M Y d) (j : Nat) :=
  if h : ∃ i, i≤j ∧ ∃ a, p t i j a then
    some (one (p t h.choose j) (v t h.choose j))
  else none

def value (p : Tape A M Y d → Nat → Nat → J → Prop)
    (v : Tape A M Y d → Nat → Nat → J → V) (t : Tape A M Y d) (j : Nat) :=
  (observe p v t j).join

variable {p : Tape A M Y d → Nat → Nat → J → Prop}
    {v : Tape A M Y d → Nat → Nat → J → V}

def Unique (p : Tape A M Y d → Nat → Nat → J → Prop) :=
  ∀ {t i k j a b}, i≤j → k≤j → p t i j a → p t k j b → i=k ∧ a=b

theorem marked (here : Arc p) (price : Arc v) (uniq : Unique p) : Marked (value p v) := by
  have b : Marked (observe p v) := by
    apply Marked.retro (here.map (fun f => ∃ a, f a)) (here.two price one)
    intro t j y _
    rw [observe]
    constructor
    · split
      next h => exact fun e => ⟨_,h.choose_spec.1,h.choose_spec.2,Option.some.inj e⟩
      simp
    · rintro ⟨i,lo,⟨a,k⟩,e⟩
      have yes : ∃ i, i≤j ∧ ∃ a, p t i j a := ⟨_,lo,_,k⟩
      obtain ⟨b,r⟩ := yes.choose_spec.2
      rw [dite_eq_left yes,(uniq yes.choose_spec.1 lo r k).1]
      exact congrArg some e
  exact b.map Option.join

theorem known {a : J} (uniq : Unique p) (v : Tape A M Y d → Nat → Nat → J → V)
    (lo : i≤j) (use : p t i j a) :
    value p v t j=some (v t i j a) := by
  have yes : ∃ i, i≤j ∧ ∃ a, p t i j a := ⟨_,lo,_,use⟩
  obtain ⟨b,r⟩ := yes.choose_spec.2
  have x : ∃ a, p t i j a := ⟨_,use⟩
  rw [value,observe,dite_eq_left yes,(uniq yes.choose_spec.1 lo r use).1,one,dite_eq_left x,
    (uniq lo lo x.choose_spec use).2]
  rfl

theorem used {z : V} (ok : value p v t j=some z) :
    ∃ i a, i≤j ∧ p t i j a ∧ v t i j a=z := by
  unfold value observe at ok
  split at ok
  next h =>
    rw [one,dite_eq_left h.choose_spec.2] at ok
    exact ⟨_,_,h.choose_spec.1,h.choose_spec.2.choose_spec,Option.some.inj ok⟩
  contradiction

end Earlier
end
end GSH.Mixed.Cold
