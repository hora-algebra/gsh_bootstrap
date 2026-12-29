module

public import GSH.Calibration.Late
public import GSH.Calibration.Coding

@[expose] public section

/-!
Apply the two enlargements in order, first a slot for the
control at hard rights and then a full level divisible by the
observer period. Neither enlargement changes the projected
reader or its input alphabet.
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

variable {State : Type} {cycle : Cold.Cycle State} {π₀ keep : Nat}
    {budget : Cold.Budget cycle e.early.d.toNat P.τ keep}

namespace Calibration

variable {Fields Keys Origins Data : Type} {length : Nat} {μ : Products M}
    {G₀ : Hot.Agenda T p Data Keys Origins Fields e.early.d.toNat}


structure Phase (G₀ : Hot.Agenda T p Data Keys Origins Fields e.early.d.toNat)
    (length : Nat) (μ : Products M) (P : Area k) where
  step : G₀.Clock length P.τ μ.order
  slot : Coding step.read.C.Prefix
  stage : Level (k.more slot.size)
  good : step.budget.m∣stage.W.toNat

theorem phase (G₀ : Hot.Agenda T p Data Keys Origins Fields e.early.d.toNat)
    (ready : G₀.Ready length) (μ : Products M) (P : Area k)
    (lower : Nat) (floor : Int) :
    ∃ φ : Phase G₀ length μ P, lower<φ.step.budget.m ∧ floor<φ.stage.W := by
  obtain ⟨u,h⟩ := G₀.clocks ready P.τ μ.positive lower
  obtain ⟨v⟩ := posts u.read.C
  obtain ⟨r,l,d⟩ := next (P.more v.size) u.budget floor
  exact ⟨⟨u,v,r,d⟩,h,l⟩

namespace Phase
variable (φ : Phase G₀ length μ P)

abbrev enlarged := k.more φ.slot.size
abbrev area := P.more φ.slot.size
abbrev Post := φ.enlarged.post
abbrev Title (Y : Type) := Entrance e.early.d.toNat × φ.step.read.Display × Y

def save (z : φ.step.read.C.Prefix) : φ.Post := φ.slot.put z
def load (i : φ.Post) : φ.step.read.C.Prefix := φ.slot.read i

theorem saved (z : φ.step.read.C.Prefix) : φ.load (φ.save z)=z :=
  φ.slot.recover z

abbrev System (Y : Type) (c : Nat) := φ.stage.System (φ.Title Y) c

theorem compile (ready : G₀.Ready length) (extra : Listed Y) (c : Nat) :
    Nonempty (φ.System Y c) :=
  φ.stage.compile ready.outputs
    ((Entrance.listed _).prod ((φ.step.read.displays ready.outputs).prod extra)) c

variable (N : φ.System Y c) (reserve : Nat) (letter : A)
def dial : Meter (φ.area.control N reserve letter) :=
  numbers φ.area φ.step N reserve letter φ.good

theorem correct (ready : G₀.Ready length) (mature : μ.order≤P.τ) :
    Hot.Prepared (φ.dial N reserve letter) T φ.step.read :=
  prepared φ.area φ.step N reserve letter φ.good ready mature

end Phase
end Calibration
end
end GSH.Fixture

