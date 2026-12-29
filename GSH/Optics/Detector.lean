module

public import GSH.Optics.Reading

@[expose] public section

/-!
The short left detector remembers the overlap value -1
until the last projection to a nonnegative gap. Every long
label is separated from the entire signed window.
-/
set_option autoImplicit false
namespace GSH.Fixture
noncomputable section
open Classical Mixed Mixed.PacketSpec Setup Dispatch Necklaces Terminal
variable {A M V J H E X Y : Type} {T : Avoider.Action A M V} {p : Param}
    {U : Beacon.Tables p} {n : Nat} {D : Beacon.Ports U n}
    {K : Service T p} {c : Nat}
    {G : Pinning.Config E K.n K.τ} {S : Station K G}
    {L : Orbit.Lamp A} {a : Orbit.Factors L} {clock : Clock D a}
    {C : Equipment S D L.Q} {π : CountClock.Plan J H S.tag}
    {d z reach Ys width margin x y m : Int}

variable {e : Line C a} {k : First e} {r : Level k}
    {i : Int} {b j : Nat}

open CountClock
variable {q u v : Int} {N : r.System Y c}
    {l l' w : N.Arm} {src : N.Sender} {tgt : N.Receiver}
    {α : k.Opening} {β : k.Closing} {γ : k.Label}
    {Aux : Type}

namespace Reading

def pick (f : X → Prop) : Option X :=
  if h : ∃ x, f x then some h.choose else none

theorem pick_eq {f : X → Prop} {x : X} (h : ∀ a, f a ↔ a=x) : pick f=some x := by
  have p : ∃ a, f a := ⟨x,(h x).mpr rfl⟩
  rw [pick,dite_eq_left p,(h _).mp p.choose_spec]

theorem pick_none {f : X → Prop} (h : ∀ a, ¬f a) : pick f=none :=
  dite_eq_right fun p => h _ p.choose_spec

variable (v : Reading k)
def signed := pick (fun x => -1≤x ∧ x≤k.Z ∧
  v.residue%k.bottom.codeMod=x%k.bottom.codeMod)
def issued := pick (fun t => k.bottom.long t v.residue)
def brief := pick v.detects

theorem front (cnt : N.Contact m z (.short x) (.long w))
    (v₀ : N.name w.tag=.inl (α,β)) :
    (direct N m).signed=some x ∧ (direct N m).issued=none := by
  obtain ⟨u,no⟩ := cnt.from_short v₀
  constructor
  · apply pick_eq
    intro y
    rw [code]
    constructor
    · rintro ⟨a,b,c⟩;exact (u y a b c).symm
    · rintro rfl
      have h : -1≤y ∧ y≤k.Z := cnt.send
      have e := (cnt.right_single v₀).1
      rw [Machine.Sender.literal] at e
      exact ⟨h.1,h.2,e.symm⟩
  · apply pick_none
    intro j
    unfold Counter.Bottom.long
    rw [code]
    exact no _

theorem deep (cnt : N.Contact m z (.long l) (.long w))
    (u : N.name l.tag=.inr γ) (v₀ : N.name w.tag=.inl (α,β)) :
    (direct N m).signed=none ∧ (direct N m).issued=some γ := by
  obtain ⟨bad,h⟩ := cnt.from_long u v₀
  constructor
  · apply pick_none
    intro x
    rw [code]
    exact fun ⟨a,b,c⟩ => bad x a b c
  · apply pick_eq
    intro t
    unfold Counter.Bottom.long
    rw [code]
    exact h _

end Reading
end
end GSH.Fixture

