module

public import GSH.Ashore.Exact

@[expose] public section

/-!
Each proposed physical right names the displacement on its
original model word and the post for a possible hard closing.
The Activated predicate covers both a low mismatch and a
single right next to a high arm.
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


def closing (_h : W.Issued start α ω post title l w) : k.Closing :=
  k.closer ω post W.outgoing (W.run.count R₀)

theorem named : N.name w.tag=.inl (α,h.closing) := h.other

structure Activated (h : W.Issued start α ω post title l w)
    (z₁ w₂ : Word A) (Z : Geom.Group A) (a₃ : Nat) : Prop where
  room : Trial.East (P.chart N reserve letter) h.trial w₂
  atCut : Geom.Group.East (P.control N reserve letter) z₁ Z a₃
  slide : Geom.Slide (P.chart N reserve letter) z₁ (h.trial.apply w₂) a₃ h.trial.b
  contact : (Reading.direct N (Z.run.count (P.chart N reserve letter))).names.right=some h.closing

namespace Activated
variable {h} (hit : h.Activated z₁ w₂ Z a₃)
include hit

theorem bit : ((K₀).kind (Z.run.count R₀)).right :=
  by rw [Area.kind,Reading.right_flag,hit.contact];rfl

theorem requested : (K₀).trim (Z.run.count R₀)=W.outgoing.val := by
  rw [Area.trim,Reading.index,hit.contact]; rfl

theorem external : (Reading.direct N (Z.run.count R₀)).external=post :=
  Reading.external_some hit.contact

end Activated
end Issued
end LowSite
end
end GSH.Fixture

