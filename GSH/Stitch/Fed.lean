module

public import GSH.Stitch.Receipt

@[expose] public section

/-!
Unilateral chronology for a low proposal. The equality of
the incoming display, and all its admissibility requirements,
are checked on the original raw word.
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

variable {W : LowSite (P.control N reserve letter) w₁ B₀}
variable {ω : Incidence.Closing D M V} {post : k.post} {title : Y}

namespace LowSite

namespace Issued
variable (h : W.Issued start α ω post title l w)

variable {length : Nat}
    {G₀ : Hot.Agenda T p (Highlights.Alphabet k s b) Keys Origins Fields e.early.d.toNat}
    {δ₀ : (G₀.queries length).Reader} {ask : Wake.Request δ₀ k.post}
    {feed : Y → δ₀.Display}

variable {J₀ : Wake.Source length δ₀ k.post}


structure Fed (_h : W.Issued start α ω post title l w)
    (J₀ : Wake.Source length δ₀ k.post) (ask : Wake.Request δ₀ k.post)
    (f : Defaults D M V) (feed : Y → δ₀.Display) : Prop where
  length_ok : length≤80*(ground N reserve).base
  earlier : Wake.Before length J₀.used (W.slice.left T
    (Highlights.port N s f b (P.chart N reserve letter) w₁))
  initial : feed title=J₀.enters T ask (W.slice.left T
    (Highlights.port N s f b (P.chart N reserve letter) w₁))

namespace Fed
variable {h} (d₀ : h.Fed J₀ ask f feed)
include d₀

theorem supported : Wake.Supported length δ₀ (feed title) := by
  rw [d₀.initial]
  exact J₀.advance T ask d₀.earlier.proper

def update : Wake.Source length δ₀ k.post :=
  h.receipt ask f d₀.length_ok d₀.supported

theorem sound (view : Trial.East R₀ h.trial w₂) :
    d₀.update.Sound ask (h.birth ask f feed w₂)
      (Geom.Control.project K₀ (h.trial.apply w₂) T
        (Highlights.port N s f b R₀ (h.trial.apply w₂))) :=
  h.seen view d₀.length_ok d₀.supported

theorem follows {B : Barrier} (W₂ : LowSite K₀ w₁ B) (early : W.run.Before W₂.run) :
    Wake.Before length d₀.update.used
      (W₂.slice.left T (Highlights.port N s f b R₀ w₁)) :=
  W.slice.reach W₂.slice early d₀.length_ok T _

end Fed
end Issued
end LowSite
end
end GSH.Fixture

