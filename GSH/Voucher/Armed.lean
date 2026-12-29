module

public import GSH.Voucher.Awake

@[expose] public section

/-!
All low testing fields are physically available. This includes
an arbitrary external control state, a display and further
finite data independent of that right-hand state.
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
variable {q : Int} {N : r.System Y c}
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

variable {Keys Origins Objects Fields : Type}
variable {I : Inquiry (Geom.Symbol A M (Highlights.Alphabet k s b) e.early.d.toNat) Fields V}
variable {reader : I.Reader} {door : Interface reader k.post}
variable {f : Defaults D M V}
variable {Y₀ : Meter (P.control N reserve letter)}
variable {start : Y → Entrance e.early.d.toNat}
variable {readout : Y → reader.Display}




variable {Q₁ Q₂ Z : Geom.Group A} {z₁ z₂ : Word A}
    {L₁ L₂ : Trial.Cut A}

variable {B₀ : Barrier}

namespace Calibration.Phase

variable {Fields Keys Origins : Type} {length : Nat} {μ : Products M}
    {G₀ : Hot.Agenda T p (Highlights.Alphabet k s b) Keys Origins Fields e.early.d.toNat}
    {φ : Calibration.Phase G₀ length μ P}
    {N' : φ.System Y c}
    {W : LowSite (φ.area.control N' reserve letter) w₁ B₀}


def inlet (φ : Calibration.Phase G₀ length μ P) (title : φ.Title Y) := title.1
def reading (φ : Calibration.Phase G₀ length μ P) (title : φ.Title Y) := title.2.1

theorem armed (W : LowSite (φ.area.control N' reserve letter) w₁ B₀)
    (enough : 9<c)
    (α : k.Opening) (ω : Incidence.Closing D M V) (post : φ.step.read.C.Prefix)
    (previous : φ.step.read.Display) (extra : Y) :
    ∃ l w, W.Issued φ.inlet α ω (φ.save post) (W.entranceData,previous,extra) l w :=
  W.choose enough α ω _ _ rfl

theorem choices (W : LowSite (φ.area.control N' reserve letter) w₁ B₀)
    (α : k.Opening) (ω : Incidence.Closing D M V) (post : φ.step.read.C.Prefix)
    (previous : φ.step.read.Display) (extra : Y) :
    N'.Supply fun i => ∃ l w, l.tag=i ∧
      W.Issued φ.inlet α ω (φ.save post) (W.entranceData,previous,extra) l w :=
  W.issued α ω _ _ rfl

end Calibration.Phase
end
end GSH.Fixture

