module

public import GSH.Survivors.Transport

@[expose] public section

/-!
The two unilateral tests use independent placements. An
original placement itself retains a model low match under
all admissible right continuations.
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


structure Ticket (P : Area k) (N : r.System Y c) (reserve : Nat) (letter : A)
    (start : Y → Entrance e.early.d.toNat) (J : Trial.Cut A)
    (B : Geom.Group A) (l w : N.Arm) : Prop where
  division : Trial.Division (P.control N reserve letter) J B
  initial : LowSender P N reserve letter l J.a J.word B start
  final : LowReceipt P N reserve letter w J.b J.word B
  same : l.tag=w.tag

namespace Ticket
variable (t : Ticket P N reserve letter start L₁ B₁ l w)
include t

theorem applied (e : Trial.East R₀ L₁ w₁) :
    Agreed P N reserve letter w L₁.b (L₁.apply w₁) B₁
      (place K₀ (t.division.applied e).good.1).prior start := by
  have west : Geom.Group.West K₀ (L₁.apply w₁) B₁ L₁.a :=
    ⟨(t.division.applied e).good,t.division.left.place,t.division.left.span⟩
  have left := t.initial.send (e.before.smaller (Nat.le_refl _)
    (Nat.le_trans L₁.order L₁.low))
    (show Trial.WestLow K₀ (L₁.apply w₁) L₁.a B₁ B₁ from
      ⟨west,⟨rfl,rfl,rfl⟩,rfl⟩)
  have right : LowReceipt P N reserve letter w L₁.b (L₁.apply w₁) B₁ :=
    ⟨t.division.applied e,t.final.age,t.final.valid,t.final.low⟩
  exact left.joined right t.same

theorem issued (z₁ z₂ : Word A)
    (h : Trial.WestLow K₀ (L₁.join z₁ z₂) L₁.a B₁ Z) :
    LowSender P N reserve letter l L₁.a (L₁.join z₁ z₂) Z start :=
  t.initial.send (L₁.western R₀ z₁ z₂) h

end Ticket
end
end GSH.Fixture

