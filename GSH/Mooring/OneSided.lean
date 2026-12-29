module

public import GSH.Mooring.Ports
public import GSH.Mixed.Geom.PanelBearer

@[expose] public section

/-!
Single-incidence contacts also recover the exact original
payload. This lifts a mixed panel result to its state transfer.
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

open Geom CountClock.Machine
variable {pin : Pins (P.control N reserve letter)}

theorem toHigh (s : GSH.Sites.Scale) (f : Defaults D M V) (b : Nat)
    (high : Trial.Band pin L₁) (offer : OffersEast N K₀ L₁.word L₁.b)
    (east : Trial.East R₀ L₁ z₂)
    (span : Trial.WestLow K₀ (h.trial.join z₁ z₂) h.trial.a (block W l w) Z)
    (link : Group.ToHigh K₀ (h.trial.join z₁ z₂) Z (h.trial.resume z₁)) :
    h.Revealed Z := by
  have data := PanelRead.area P N reserve letter s f b
  have moved := offer.splice high east (h.trial.given z₁ z₂ L₁ pin.covariant)
  obtain ⟨target,ok,no,age⟩ := moved.find data span.west.good link
  have x : l.face.age N.s=Z.x := by rw [span.same];exact h.asLeft.age
  have cnt := data.contact span.west.good (src:=.long l) h.left ok x age
  unfold Revealed
  rw [Reading.from_left cnt h.primary no]

theorem fromHigh {base : Nat} {tag : S.tag} (f : Defaults D M V) (b : Nat)
    (west : PanelRead.PhysicalWest N pin L₁.word s base L₁.a tag)
    (view : Trial.East R₀ h.trial z₂)
    (span : Trial.EastLow K₀ (L₁.join z₁ z₂) h.trial.b (L₁.resume z₁) (block W l w) Z)
    (link : Group.ToLow K₀ (L₁.join z₁ z₂) L₁.a Z) :
    h.Activated (L₁.join z₁ z₂) z₂ Z (L₁.resume z₁) := by
  have data := PanelRead.area P N reserve letter s f b
  have moved := west.splice (L₁.western R₀ z₁ z₂)
  have slide := L₁.given z₁ z₂ h.trial pin.covariant
  have y : w.face.age N.s=Z.y := by rw [span.same];exact h.asRight.age
  rcases moved.select span.east.good link with short|⟨l',γ,valid,name,x,_⟩
  · have ok : (Sender.short (M:=N) Z.x).valid := by
      have := data.early
      exact ⟨by omega,by omega⟩
    have cnt := data.contact span.east.good (tgt:=.long w) ok h.right (Sender.literal ..) y
    exact h.single view span.east slide cnt rfl
  have no : (Sender.long (M:=N) l').inc=none := by rw [Sender.inc,name];rfl
  have cnt := data.contact span.east.good (src:=.long l') (tgt:=.long w) valid h.right x y
  exact h.single view span.east slide cnt no

end Issued
end LowSite
end
end GSH.Fixture

