module

public import GSH.Voucher.View

@[expose] public section

/-! The supplied right display is exactly the one
after executing the original low term. -/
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

include h

theorem entered : start (N.data l.tag).extras=W.entranceData := by rw [h.chosen,h.verified]

theorem exit (fits : Fits k s) (prepared : Hot.Prepared Y₀ T reader)
    (door : Interface reader k.post) (f : Defaults D M V) (readout : Y → reader.Display)
    (view : Trial.East R₀ h.trial w₂) :
    Agreed.measure Y₀ door f readout w (h.trial.apply w₂) (block W l w)
      (place K₀ (h.division.applied view).good.1).prior=
    door.walk T (readout title) (W.run.frame K₀ w₁ W.slice.prior T
      (Highlights.port N s f b R₀ w₁ W.run W.slice.prior)).emit := by
  have e₀ := h.ticket.measured_frame fits prepared door f readout
  rw [h.toDelivered.right_title] at e₀
  exact (h.ticket.measured_at view Y₀ door f readout).symm.trans e₀

theorem pre (z₁ z₂ : Word A)
    (left : Trial.WestLow K₀ (h.trial.join z₁ z₂) h.trial.a (block W l w) Z)
    (s : GSH.Sites.Scale) (f : Defaults D M V) (b : Nat) :
    W.slice.left T (Highlights.port N s f b R₀ w₁)=
    (place K₀ left.west.good.1).left T (Highlights.port N s f b R₀ (h.trial.join z₁ z₂)) :=
  (W.slice.same (place K₀ left.west.good.1) (h.trial.western R₀ z₁ z₂)
    left.stem.start.symm (west_room h.division.left) T (Highlights.port N s f b R₀ w₁)).2

end Issued
end LowSite
end
end GSH.Fixture

