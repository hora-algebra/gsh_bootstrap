module

public import GSH.Voucher.Offer

@[expose] public section

/-! The corresponding original trial and its two halves. -/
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

def placed := Area.place W.support h.toDelivered

def trial : Trial.Cut A := Trial.low W.offer h.placed

omit h in
def block (W : LowSite K₀ w₁ B₀) (l w : N.Arm) :=
  Trial.aligned B₀ W.pitch W.line (l.face.age N.s).toNat (w.face.age N.s).toNat
    (N.s.pads (W.run.count R₀)).toNat

theorem division : Trial.Division K₀ h.trial (block W l w) :=
  Area.division W.offer W.support h.toDelivered

theorem available : h.trial.place R₀ (.low B₀) :=
  Trial.low_place W.offer h.placed

theorem west : LowSender P N reserve letter l h.trial.a h.trial.word (block W l w) start := by
  refine ⟨h.division.left,?_,h.left,⟨_,_,h.primary⟩,?_⟩
  · exact Int.toNat_of_nonneg (by have := h.toDelivered.leads;have := N.s.basePos;omega)
  rw [h.chosen,h.verified]
  rfl

theorem east : LowReceipt P N reserve letter w h.trial.b h.trial.word (block W l w) := by
  refine ⟨h.division.right,?_,h.right,⟨_,_,h.other⟩⟩
  exact Int.toNat_of_nonneg (by have := h.toDelivered.leads;have := N.s.basePos;omega)

theorem ticket : Ticket P N reserve letter start h.trial (block W l w) l w :=
  ⟨h.division,h.west,h.east,h.same⟩

end Issued
end LowSite
end
end GSH.Fixture

