module

public import GSH.Tether.Port

@[expose] public section

/-!
Read a same-tag receiver by one compatible support. The answer
agrees with every compatible sender, including the actual word.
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

variable {Keys Origins Objects Fields : Type}
variable {I : Inquiry (Geom.Symbol A M (Highlights.Alphabet k s b) e.early.d.toNat) Fields V}
variable {reader : I.Reader} {door : Interface reader k.post}
variable {f : Defaults D M V}
variable {Y₀ : Meter (P.control N reserve letter)}
variable {start : Y → Entrance e.early.d.toNat}
variable {readout : Y → reader.Display}





namespace Agreed

def measure (Y₀ : Meter K₀) (door : Interface reader k.post)
    (f : Defaults D M V) (readout : Y → reader.Display) (w : N.Arm)
    (word : Word A) (B : Geom.Group A) (p : Geom.Prior) :=
  Y₀.lookup door T (Y₀.index B.run word p) (readout (N.data w.tag).extras)
    (Highlights.recover N s f b B.run.q w (Highlights.motif R₀ B.run))

variable (h : Agreed P N reserve letter w a₁ w₁ B₁ p₁ start)
include h

theorem replay (t : Agreed P N reserve letter w a₂ w₂ B₂ p₂ start)
    (slide : Geom.Slide R₀ w₁ w₂ a₁ a₂)
    (fits : Fits k s) (div : Y₀.m∣r.W.toNat) :
    Y₀.lookup door T (Y₀.index B₁.run w₁ p₁) (readout (N.data w.tag).extras)
      (Highlights.port N s f b R₀ w₁ B₁.run p₁)=measure Y₀ door f readout w w₂ B₂ p₂ := by
  have same := h.matchable t slide
  rw [measure,same.known Y₀ div,same.payload fits f b,t.payload fits f b]

theorem run (t : Agreed P N reserve letter w a₂ w₂ B₂ p₂ start)
    (slide : Geom.Slide R₀ w₁ w₂ a₁ a₂)
    (fits : Fits k s) (div : Y₀.m∣r.W.toNat)
    (ready : Hot.Prepared Y₀ T reader) :
    door.walk T (readout (N.data w.tag).extras)
      (B₁.run.frame K₀ w₁ p₁ T (Highlights.port N s f b R₀ w₁ B₁.run p₁)).emit =
    measure Y₀ door f readout w w₂ B₂ p₂ := by
  obtain ⟨Z,lead,step⟩ := ready.late
  erw [←Y₀.lookup_correct door T ready.stable lead step _ _ h.ok h.large]
  exact h.replay t slide fits div

end Agreed
end
end GSH.Fixture

