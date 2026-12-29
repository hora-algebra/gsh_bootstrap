module

public import GSH.Tether.Measure

@[expose] public section

/-!
At a genuine low tag match the actual launch verification uses
the sender's past. The receipt uses any suffix-compatible
support satisfying the title. Their agreement is sufficient for
the common chronological interface.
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




variable {engine : Hot.Rules A M (Highlights.Alphabet k s b) k.post Origins Objects Keys V e.early.d.toNat}
variable {link : Hot.Link engine T door}
variable {before after : Hot.ContactMark A M V (Highlights.Alphabet k s b) k.post Origins Keys e.early.d.toNat}
variable {previous next : Geom.Tape A M (Highlights.Alphabet k s b) e.early.d.toNat}
variable {left : Wire A M (Highlights.Alphabet k s b) k.post e.early.d.toNat}


namespace Agreed

def cross (h : Agreed P N reserve letter w a₁ w₁ B₁ p₁ start)
    (t : Agreed P N reserve letter w a₂ w₂ B₂ p₂ start)
    (slide : Geom.Slide R₀ w₁ w₂ a₁ a₂)
    (fits : Fits k s) (div : Y₀.m∣r.W.toNat)
    (earlier : link.seen before.toCursor previous)
    (later : link.seen after.toCursor next)
    (actual : before.state.unread=List.append (List.append left
      (B₁.run.frame K₀ w₁ p₁ T (Highlights.port N s f b R₀ w₁ B₁.run p₁)).emit)
      after.state.unread)
    (pre : door.walk T (reader.C.act previous,before.value) left=readout (N.data w.tag).extras)
    (post : measure Y₀ door f readout w w₂ B₂ p₂=(reader.C.act next,after.value)) :
    Hot.Crossing Y₀ link before after :=
  ⟨previous,next,earlier,later,B₁.run,p₁,w₁,left,Highlights.port N s f b R₀ w₁ B₁.run p₁,
    Y₀.index B₁.run w₁ p₁,readout (N.data w.tag).extras,h.ok,h.large,actual,pre,
    rfl,(h.replay t slide fits div).trans post⟩

end Agreed
end
end GSH.Fixture

