module

public import GSH.Survivors.Ticket

@[expose] public section

/-! Recover the same-support, same-tag case after arbitrary pads. -/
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

variable {v : N.Arm}

local notation "joined" => Trial.Cut.join L₁ z₁ z₂
local notation "model" => Trial.Cut.apply L₂ z₂
local notation "middle" => Trial.Cut.resume L₁ z₁


structure Coupled (P : Area k) (N : r.System Y c) (reserve : Nat) (letter : A)
    (start : Y → Entrance e.early.d.toNat) (L₁ L₂ : Trial.Cut A)
    (B₁ B₂ Z : Geom.Group A) (l v l' w : N.Arm) (z₁ z₂ : Word A) : Prop where
  initial : Ticket P N reserve letter start L₁ B₁ l v
  final : Ticket P N reserve letter start L₂ B₂ l' w
  covered : Trial.East (P.chart N reserve letter) L₂ z₂
  west : Trial.WestLow (P.control N reserve letter) (L₁.join z₁ z₂) L₁.a B₁ Z
  east : Trial.EastLow (P.control N reserve letter) (L₁.join z₁ z₂) L₂.b (L₁.resume z₁) B₂ Z
  same : l.tag=w.tag
  cov : Geom.OffsetCovariant (P.chart N reserve letter)

namespace Coupled
variable (d₀ : Coupled P N reserve letter start L₁ L₂ B₁ B₂ Z l v l' w z₁ z₂)
include d₀

theorem launch :
    Agreed P N reserve letter w middle joined Z
      (place K₀ d₀.west.west.good.1).prior start :=
  (d₀.initial.issued z₁ z₂ d₀.west).joined (d₀.final.final.receive d₀.east) d₀.same

theorem seen : Geom.Slide R₀ joined model middle L₂.b := L₁.given z₁ z₂ L₂ d₀.cov

theorem paired :
    LowMatch P N reserve letter w joined model middle L₂.b Z.run B₂.run
      (place K₀ d₀.west.west.good.1).prior
      (place K₀ (d₀.final.division.applied d₀.covered).good.1).prior :=
  d₀.launch.matchable (d₀.final.applied d₀.covered) d₀.seen

end Coupled
end
end GSH.Fixture

