module

public import GSH.Mixed.Geom.WireGuard
public import GSH.Ashore.Landing
public import GSH.Voucher.Projection

@[expose] public section

/-! Bare histories after a small low occurrence. These include the
actual history and any alternative history installed after a hard.
There is no requirement on external reset names in this comparison. -/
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

local notation "q₀" => ground N reserve

section
include h

theorem future_guard (s : GSH.Sites.Scale) (f : Defaults D M V) (b : Nat)
    (view : Trial.East R₀ h.trial w₂) (small : B₀.bulky=false) :
    Geom.Protected R₀ (W.slice.right T (Highlights.labels N s f b R₀))
      (Wire.bare (h.future s f b w₂)) 0 (Trial.reach q₀) := by
  rw [h.future_eq s f b view,Highlights.right_bare]
  exact h.suffix view small _

theorem wire_guard (s : GSH.Sites.Scale) (f : Defaults D M V) (b : Nat)
    (view : Trial.East R₀ h.trial w₂) (small : B₀.bulky=false) :
    Geom.Protected R₀ (Wire.bare (W.slice.right T (Highlights.port N s f b R₀ w₁)))
      (Wire.bare (h.future s f b w₂)) 0 (Trial.reach q₀) := by
  rw [Highlights.right_bare]
  exact h.future_guard s f b view small

end

variable {a₃ : Nat}

namespace Activated
variable {h} (hit : h.Activated z₁ w₂ Z a₃)
include hit

theorem suffix_guard (s : GSH.Sites.Scale) (f : Defaults D M V) (b : Nat)
    (small : B₀.bulky=false) :
    Geom.Protected R₀ (W.slice.right T (Highlights.labels N s f b R₀))
      (hit.source.right T (Highlights.labels N s f b R₀)) 0 (Trial.reach q₀) := by
  have z := h.future_guard s f b hit.room small
  rw [hit.future s f b,Highlights.right_bare] at z
  exact z

theorem actual_guard (s : GSH.Sites.Scale) (f : Defaults D M V) (b : Nat)
    (small : B₀.bulky=false) :
    Geom.Protected R₀ (Wire.bare (W.slice.right T (Highlights.port N s f b R₀ w₁)))
      (Wire.bare (hit.source.right T (Highlights.port N s f b R₀ z₁))) 0 (Trial.reach q₀) := by
  rw [←hit.future s f b]
  exact h.wire_guard s f b hit.room small

end Activated
end Issued
end LowSite
end
end GSH.Fixture
