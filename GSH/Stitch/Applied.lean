module

public import GSH.Stitch.Reach

@[expose] public section

/-!
A genuine receipt sees the continuation of the projection
made on its input word with exactly the consumed prefix
replaced by the previously assigned reading.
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


namespace Ticket
variable (t : Ticket P N reserve letter start L₁ B₁ l w)
include t

theorem frame (east : Trial.East R₀ L₁ w₁) (b₀ : Aux) :
    B₁.run.frame K₀ L₁.word (place K₀ t.division.left.good.1).prior T b₀=
    B₁.run.frame K₀ (L₁.apply w₁) (place K₀ (t.division.applied east).good.1).prior T b₀ := by
  rw [t.prior east]
  simp only [Geom.Run.frame,Geom.Run.initial,Geom.Run.terminal,Geom.Run.deleted,
    replay_plan t.division east]

theorem through (east : Trial.East R₀ L₁ w₁) (o : Geom.Run A → Geom.Prior → Aux) :
    (place K₀ t.division.left.good.1).used T o=
    (place K₀ (t.division.applied east).good.1).used T o := by
  have before := (place K₀ t.division.left.good.1).same
    (place K₀ (t.division.applied east).good.1) east.before rfl
    (Nat.le_trans (west_room t.division.left) (Nat.le_trans L₁.order L₁.low)) T o
  rw [Slice.used,Slice.used,before.2,t.frame east,t.prior east]

end Ticket
end
end GSH.Fixture

