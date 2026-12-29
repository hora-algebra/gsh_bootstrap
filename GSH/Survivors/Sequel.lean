module

public import GSH.Survivors.Coupled

@[expose] public section

/-!
The real future read by an agreed receiver, including the
entire word beyond the visible part of the receiver test.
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

variable {v : N.Arm}

local notation "joined" => Trial.Cut.join L₁ z₁ z₂
local notation "model" => Trial.Cut.apply L₂ z₂
local notation "middle" => Trial.Cut.resume L₁ z₁

namespace Coupled
variable (d₀ : Coupled P N reserve letter start L₁ L₂ B₁ B₂ Z l v l' w z₁ z₂)


abbrev original := place K₀ d₀.initial.division.left.good.1
abbrev actual := place K₀ d₀.west.west.good.1
abbrev ideal := place K₀ (d₀.final.division.applied d₀.covered).good.1

variable (s : GSH.Sites.Scale) (f : Defaults D M V) (b : Nat)

theorem past :
    d₀.original.prior=d₀.actual.prior ∧
    d₀.original.left T (Highlights.port N s f b R₀ L₁.word)=
    d₀.actual.left T (Highlights.port N s f b R₀ joined) :=
  d₀.original.same d₀.actual (L₁.western R₀ z₁ z₂) d₀.west.stem.start.symm
    (west_room d₀.initial.division.left) T (Highlights.port N s f b R₀ L₁.word)

theorem rest :
    d₀.actual.right T (Highlights.port N s f b R₀ joined)=
    d₀.ideal.right T (Highlights.port N s f b R₀ model) :=
  d₀.paired.tails.rest (d₀.actual.actual T (Highlights.port N s f b R₀ joined))
    (d₀.ideal.actual T (Highlights.port N s f b R₀ model))
    (Highlights.copies N s f b _ _ _ _) d₀.paired.position

theorem title (fits : Fits k s) (div : Y₀.m∣r.W.toNat) :
    Y₀.index Z.run joined d₀.actual.prior=Y₀.index B₂.run model d₀.ideal.prior ∧
    Highlights.port N s f b R₀ joined Z.run d₀.actual.prior=
      Highlights.recover N s f b B₂.run.q w (Highlights.motif R₀ B₂.run) :=
  ⟨d₀.paired.known _ div,(d₀.paired.payload fits f b).trans
    ((d₀.final.applied d₀.covered).payload fits f b)⟩

end Coupled
end
end GSH.Fixture

