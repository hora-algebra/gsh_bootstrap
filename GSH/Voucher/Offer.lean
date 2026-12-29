module

public import GSH.Voucher.Site

@[expose] public section

/-! Issue a full family of physical low pairs for any
prescribed primaries and extras at the offered support. -/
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


structure Issued (W : LowSite (P.control N reserve letter) w₁ B₀)
    (start : Y → Entrance e.early.d.toNat)
    (α : k.Opening) (ω : Incidence.Closing D M V) (post : k.post) (title : Y)
    (l w : N.Arm) : Prop extends
    Reading.Delivered N (W.run.count (P.chart N reserve letter))
      α ω post W.outgoing title l w where
  verified : start title=W.entranceData

theorem issued (W : LowSite K₀ w₁ B₀) (α : k.Opening)
    (ω : Incidence.Closing D M V) (post : k.post) (title : Y)
    (verified : start title=W.entranceData) :
    N.Supply fun i => ∃ l w, l.tag=i ∧ W.Issued start α ω post title l w := by
  have h : 200≤N.s.theta (W.run.count R₀) := by
    have z := W.width
    rw [Area.turn] at z
    omega
  apply (Reading.supplies N _ h α ω post W.outgoing title).mono
  rintro i ⟨l,w,eq,del⟩
  exact ⟨l,w,eq,del,verified⟩

theorem choose (W : LowSite K₀ w₁ B₀) (enough : 9<c) (α : k.Opening)
    (ω : Incidence.Closing D M V) (post : k.post) (title : Y)
    (verified : start title=W.entranceData) :
    ∃ l w, W.Issued start α ω post title l w := by
  obtain ⟨_,l,w,_,h⟩ := (W.issued α ω post title verified).first enough
  exact ⟨l,w,h⟩

end LowSite
end
end GSH.Fixture

