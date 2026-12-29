module

public import GSH.Survivors.Halves

@[expose] public section

/-! Transport the arithmetic halves through the literal raw views. -/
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


theorem west_room {g : RawScale} {R : Raw A g} {S₀ : Geom.Control R}
    (u : Geom.Group.West S₀ w₁ B₁ a₁) :
    B₁.run.lo+g.base≤a₁ := by
  have := u.place
  have := u.span
  have := u.good.bounds
  have := Geom.Group.Good.left_length B₁ R
  have := Nat.le_mul_of_pos_right B₁.x u.good.1.positive
  omega

namespace LowSender
variable (u : LowSender P N reserve letter l a₁ w₁ B₁ start)
include u

theorem send (clip : Geom.Fragment R₀ w₁ w₂ 0 a₁)
    (left : Trial.WestLow K₀ w₂ a₁ B₁ B₂) :
    LowSender P N reserve letter l a₁ w₂ B₂ start := by
  refine ⟨left.west,by rw [left.same,u.age],u.valid,u.low,?_⟩
  have h := (place K₀ u.west.good.1).same (place K₀ left.west.good.1)
    clip left.stem.start.symm (west_room u.west) T (fun _ _ => ())
  rw [u.tick,entrance,entrance,h.1,Geom.Run.entry,Geom.Run.entry,
    left.stem.starts,left.stem.period]

end LowSender

theorem LowReceipt.receive (v : LowReceipt P N reserve letter w a₁ w₁ B₁)
    (right : Trial.EastLow K₀ w₂ a₁ a₂ B₁ B₂) :
    LowReceipt P N reserve letter w a₂ w₂ B₂ :=
  ⟨right.east,by rw [right.same,v.age],v.valid,v.low⟩

end
end GSH.Fixture

