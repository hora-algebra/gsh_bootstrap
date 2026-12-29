module

public import GSH.Survivors.Sequel

@[expose] public section

/-!
A local chronological check on each original low cut now
suffices. The opposite name may have a different witness word
without any change to the conclusion.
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

variable {engine : Hot.Rules A M (Highlights.Alphabet k s b) k.post Origins Objects Keys V e.early.d.toNat}
variable {link : Hot.Link engine T door}
variable {before after : Hot.ContactMark A M V (Highlights.Alphabet k s b) k.post Origins Keys e.early.d.toNat}
variable {previous next : Geom.Tape A M (Highlights.Alphabet k s b) e.early.d.toNat}
variable {left : Wire A M (Highlights.Alphabet k s b) k.post e.early.d.toNat}


def dwell (s : GSH.Sites.Scale) (f : Defaults D M V) (b : Nat) :=
  Z.run.frame K₀ joined d₀.actual.prior T (Highlights.port N s f b R₀ joined Z.run d₀.actual.prior)

def cross (fits : Fits k s) (div : Y₀.m∣r.W.toNat)
    (earlier : link.seen before.toCursor previous)
    (later : link.seen after.toCursor next)
    (inlet : before.state.unread=List.append (List.append left (d₀.dwell s f b).emit)
      (d₀.actual.right T (Highlights.port N s f b R₀ joined)))
    (outlet : after.state.unread=d₀.ideal.right T (Highlights.port N s f b R₀ model))
    (pre : door.walk T (reader.C.act previous,before.value) left=readout (N.data l.tag).extras)
    (post : Agreed.measure Y₀ door f readout w model B₂ d₀.ideal.prior=
      (reader.C.act next,after.value)) :
    Hot.Crossing Y₀ link before after := by
  rw [d₀.rest s f b,←outlet] at inlet
  rw [d₀.same] at pre
  exact d₀.launch.cross (d₀.final.applied d₀.covered) d₀.seen fits div
    earlier later inlet pre post

end Coupled
end
end GSH.Fixture

