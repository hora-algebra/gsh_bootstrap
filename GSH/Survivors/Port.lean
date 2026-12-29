module

public import GSH.Survivors.After

@[expose] public section

/-! Payloads depend only on the period and its full copy count. -/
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

variable {Keys Origins Objects Fields : Type}
variable {I : Inquiry (Geom.Symbol A M (Highlights.Alphabet k s b) e.early.d.toNat) Fields V}
variable {reader : I.Reader} {door : Interface reader k.post}
variable {f : Defaults D M V}
variable {Y₀ : Meter (P.control N reserve letter)}
variable {start : Y → Entrance e.early.d.toNat}
variable {readout : Y → reader.Display}




variable {t₁ t₂ : Geom.Tape A M (Highlights.Alphabet k s b × k.post) (ground N reserve).d}
variable {U₁ : Geom.Panel (P.control N reserve letter) w₁ T t₁}
variable {U₂ : Geom.Panel (P.control N reserve letter) w₂ T t₂}


namespace Highlights

theorem copies {g : RawScale} {R : Raw A g} {Z : Geom.Control R}
    (N : r.System Y c) (s : GSH.Sites.Scale) (f : Defaults D M V) (b : Nat)
    (a₁ a₂ : Nat) (w₁ w₂ : Word A) :
    Geom.Copies Z w₁ w₂ a₁ a₂ (port N s f b R w₁) (port N s f b R w₂) := by
  intro F G h p q
  rw [port,port,motif,motif,h.period,h.count,h.phase]

end Highlights

namespace LowMatch

theorem rest (h : LowMatch P N reserve letter w w₁ w₂ a₁ a₂
    U₁.run U₂.run U₁.prior U₂.prior)
    (first : U₁.Actual (Highlights.port N s f b R₀ w₁))
    (second : U₂.Actual (Highlights.port N s f b R₀ w₂)) :
    U₁.rest=U₂.rest :=
  h.tails.rest first second (Highlights.copies N s f b a₁ a₂ w₁ w₂) h.position

theorem same (h : LowMatch P N reserve letter w w₁ w₂ a₁ a₂
    U₁.run U₂.run U₁.prior U₂.prior)
    (first : U₁.Actual (Highlights.port N s f b R₀ w₁))
    (second : U₂.Actual (Highlights.port N s f b R₀ w₂)) (fits : Fits k s) :
    U₁.data=U₂.data ∧ U₁.rest=U₂.rest :=
  h.tails.full_rest first second (Highlights.copies N s f b a₁ a₂ w₁ w₂) h.position (h.payload fits f b)

end LowMatch
end
end GSH.Fixture

