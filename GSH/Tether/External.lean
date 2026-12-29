module

public import GSH.Calibration.Phase

@[expose] public section

/-!
The late external hard-right slot is separate from the data
on the projected tape. It is present only when the mathematical
report includes a right name.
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


def First.external (β : k.Closing) : k.post := β.2.2.2

theorem First.restored (ω : Incidence.Closing D M V) (post : k.post)
    (j : k.offsets) (m : Int) :
    First.external (k.closer ω post j m)=post := rfl

namespace Reading
open Machine

def external (v : Reading k) : k.post :=
  (v.names.right.map First.external).getD ⟨0,Nat.zero_lt_succ _⟩

theorem external_some {v : Reading k} (h : v.names.right=some β) :
    v.external=First.external β := by rw [external,h];rfl

theorem external_mod (N : r.System Y c) (m : Int) :
    (direct N (m%N.s.period)).external=(direct N m).external :=
  congrArg _ (direct_mod N m)

theorem external_right (cnt : N.Contact m z src (.long w))
    (h : N.name w.tag=.inl (α,β)) (no : src.inc=none) :
    (direct N m).external=First.external β :=
  external_some (congrArg Counter.Status.right (from_right cnt h no))

theorem external_both {α' : k.Opening} {β' : k.Closing}
    (cnt : N.Contact m z (.long l) (.long w))
    (h : N.name l.tag=.inl (α,β)) (h' : N.name w.tag=.inl (α',β'))
    (d : l.tag≠w.tag) :
    (direct N m).external=First.external β' :=
  external_some (congrArg Counter.Status.right (from_both cnt h h' d))

end Reading
end
end GSH.Fixture

