module

public import GSH.Tether.External

@[expose] public section

/-!
If the actual closing has no right assignment, the same external
slot can record the primitive phased word to use in the restart.
The slot is not a field in the early alphabet. It is enlarged
after selection of the reader.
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

variable {s : GSH.Sites.Scale} {ρ : Pitch r.plan}
    {δ : Int} {F : Geom.Run A} {P : Area k} {reserve : Nat} {letter : A}
    {witness : Defaults D M V}

open Mixed.Cold
variable {B₁ B₂ : Geom.Group A} {F₁ F₂ : Geom.Run A}
    {p₁ p₂ : Geom.Prior} {a₁ a₂ : Nat} {w₁ w₂ : Word A}

local notation "R₀" => P.chart N reserve letter
local notation "K₀" => P.control N reserve letter

abbrev Motif (A : Type) (d : Nat) := Fin (d+1) × (Fin d → A)

namespace First
variable (k : First e) {h : Nat}

def Spacious (h : Nat) := ∃ (put : Motif A h → k.post) (read : k.post → Motif A h),
  ∀ x, read (put x)=x

def paint (x : Motif A h) : k.post :=
  if a : k.Spacious h then a.choose x else ⟨0,Nat.zero_lt_succ _⟩

def palette (a : k.Spacious h) (i : k.post) : Motif A h :=
  a.choose_spec.choose i

theorem recover_pattern (a : k.Spacious h) (x : Motif A h) :
    k.palette a (k.paint x)=x := by
  rw [paint,dite_eq_left a]
  exact a.choose_spec.choose_spec _

end First

namespace Reading
variable {h : Nat}

def assign (v : Reading k) (x : Motif A h) : k.post :=
  (v.names.right.map First.external).getD (k.paint x)

theorem assign_some {v : Reading k} (x : Motif A h) (h : v.names.right=some β) :
    v.assign x=First.external β := by rw [assign,h];rfl

theorem assign_none {v : Reading k} (x : Motif A h) (h : v.names.right=none) :
    v.assign x=k.paint x := by rw [assign,h];rfl

end Reading
end
end GSH.Fixture

