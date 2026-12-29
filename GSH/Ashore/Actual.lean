module

public import GSH.Ashore.Arrival

@[expose] public section

/-!
Two exact tests for the closing. Both allow arbitrary hidden
padding in the seam.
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

variable {α' : k.Opening} {β' : k.Closing}


theorem single 
    (room : Trial.East R₀ h.trial w₂)
    (atCut : Geom.Group.East K₀ z₁ Z a₃)
    (slide : Geom.Slide R₀ z₁ (h.trial.apply w₂) a₃ h.trial.b)
    (cnt : N.Contact (Z.run.count R₀) z src (.long w))
    (no : src.inc=none) : h.Activated z₁ w₂ Z a₃ :=
  by
    refine ⟨room,atCut,slide,?_⟩
    rw [Reading.from_right cnt h.named no]

theorem double 
    (room : Trial.East R₀ h.trial w₂)
    (atCut : Geom.Group.East K₀ z₁ Z a₃)
    (slide : Geom.Slide R₀ z₁ (h.trial.apply w₂) a₃ h.trial.b)
    (cnt : N.Contact (Z.run.count R₀) z (.long l') (.long w))
    (other : N.name l'.tag=.inl (α',β')) (diff : l'.tag≠w.tag) :
    h.Activated z₁ w₂ Z a₃ :=
  by
    refine ⟨room,atCut,slide,?_⟩
    rw [Reading.from_both cnt other h.named diff]

end Issued
end LowSite
end
end GSH.Fixture

