module

public import GSH.Ashore.Side

@[expose] public section

/-!
The true occurrence has the same physical output coordinate
relative to the receiver as the one on its continuation model.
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

variable {a₃ : Nat}

namespace Activated
variable {h} (hit : h.Activated z₁ w₂ Z a₃)
include hit


abbrev source := place K₀ hit.atCut.good.1
abbrev mirror := place K₀ (h.division.applied hit.room).good.1

theorem tails :
    AlignedTail K₀ z₁ (h.trial.apply w₂) a₃ h.trial.b Z.run (block W l w).run :=
  AlignedTail.actual hit.slide hit.atCut (h.division.applied hit.room)

theorem copy_eq :
    displacement K₀ Z.run z₁ hit.source.prior=
      displacement K₀ (block W l w).run (h.trial.apply w₂) hit.mirror.prior :=
  hit.tails.retain hit.source.ready hit.mirror.ready hit.bit
    (hit.requested.trans (congrArg Fin.val (h.ticket.measured hit.room)))

theorem retained : displacement K₀ Z.run z₁ hit.source.prior=W.outgoing :=
  hit.copy_eq.trans (h.ticket.measured hit.room).symm

theorem shift : hit.source.shift=W.slice.shift := by
  rw [Slice.shift,Slice.shift,hit.retained,hit.tails.pair.period]
  rfl

theorem position :
    Z.run.output K₀ z₁ hit.source.prior+h.trial.b=
      (block W l w).run.output K₀ (h.trial.apply w₂) hit.mirror.prior+a₃ :=
  hit.tails.shift hit.source.ready hit.mirror.ready hit.copy_eq

theorem future (s : GSH.Sites.Scale) (f : Defaults D M V) (b : Nat) :
    h.future s f b w₂=hit.source.right T (Highlights.port N s f b R₀ z₁) := by
  rw [h.future_eq s f b hit.room]
  exact (hit.tails.rest
    (hit.source.actual T (Highlights.port N s f b R₀ z₁))
    (hit.mirror.actual T (Highlights.port N s f b R₀ (h.trial.apply w₂)))
    (Highlights.copies N s f b _ _ _ _) hit.position).symm

end Activated
end Issued
end LowSite
end
end GSH.Fixture

