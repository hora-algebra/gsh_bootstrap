module

public import GSH.Ashore.Landing

@[expose] public section

/-!
The actual ordered frame displays the right primary and,
separately, the external state from the physical right.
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

variable {a₃ : Nat}
namespace Activated
variable {h} (hit : h.Activated z₁ w₂ Z a₃)
include hit


def frame (s : GSH.Sites.Scale) (f : Defaults D M V) (b : Nat) :=
  Z.run.frame K₀ z₁ hit.source.prior T
    (Highlights.port N s f b R₀ z₁ Z.run hit.source.prior)

variable (s : GSH.Sites.Scale) (f : Defaults D M V) (b : Nat)

theorem right : (hit.frame s f b).kind.right := hit.bit
theorem state : (hit.frame s f b).payload.2=post := Reading.assign_some _ hit.contact

theorem stamp : (hit.frame s f b).endTrim=W.slice.shift :=
  (hit.source.shift_eq T (Highlights.port N s f b R₀ z₁)).symm.trans hit.shift

theorem sent : (hit.frame s f b).payload.1.right=ω := by
  let x₀ := Highlights.capture N s f b Z.run.q (Z.run.count R₀)
  exact (Reading.at_close f b Z.run.q x₀.extra hit.contact).2.2

end Activated
end Issued
end LowSite
end
end GSH.Fixture

