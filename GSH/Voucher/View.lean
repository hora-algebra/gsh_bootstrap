module

public import GSH.Voucher.Projection

@[expose] public section

/-!
The low output answer can be computed on the original
receiver word. An admissible continuation recovers the same
answer, including equality when anchor decisions are near
the support boundary.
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

theorem prior (east : Trial.East R₀ L₁ w₁) :
    (place K₀ t.division.left.good.1).prior=
      (place K₀ (t.division.applied east).good.1).prior :=
  ((place K₀ t.division.left.good.1).same
    (place K₀ (t.division.applied east).good.1) east.before rfl
    (Nat.le_trans (west_room t.division.left) (Nat.le_trans L₁.order L₁.low))
    T (fun _ _ => ())).1

theorem measured_at (east : Trial.East R₀ L₁ w₁) (Y₀ : Meter K₀)
    (door : Interface reader k.post) (f : Defaults D M V) (readout : Y → reader.Display) :
    Agreed.measure Y₀ door f readout w L₁.word B₁ (place K₀ t.division.left.good.1).prior=
      Agreed.measure Y₀ door f readout w (L₁.apply w₁) B₁
        (place K₀ (t.division.applied east).good.1).prior := by
  unfold Agreed.measure Meter.index
  rw [t.prior east,replay_plan t.division east]

theorem measured_frame (fits : Fits k s) (prepared : Hot.Prepared Y₀ T reader)
    (door : Interface reader k.post) (f : Defaults D M V) (readout : Y → reader.Display) :
    Agreed.measure Y₀ door f readout w L₁.word B₁ (place K₀ t.division.left.good.1).prior=
    door.walk T (readout (N.data w.tag).extras)
      (B₁.run.frame K₀ L₁.word (place K₀ t.division.left.good.1).prior T
        (Highlights.port N s f b R₀ L₁.word B₁.run (place K₀ t.division.left.good.1).prior)).emit := by
  obtain ⟨Z,lead,step⟩ := prepared.late
  have actual := t.initial.joined t.final t.same
  rw [Agreed.measure,←actual.payload fits f b,Y₀.lookup_correct door T prepared.stable
    lead step _ _ actual.ok actual.large] <;> rfl

end Ticket
end
end GSH.Fixture

