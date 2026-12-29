module

public import GSH.PortBridge.Narrow
public import GSH.Mooring.OneSided

@[expose] public section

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
    {forms : Forms D δ₀}

variable {a₃ : Nat}
namespace Activated
variable {h} (hit : h.Activated z₁ w₂ Z a₃)
include hit
open CountClock.Machine

end Activated

open Geom CountClock.Machine
variable {pin : Pins (P.control N reserve letter)}

theorem high_small {base : Nat} {tag : S.tag} (f : Defaults D M V) (b : Nat)
    (west : PanelRead.PhysicalWest N pin L₁.word s base L₁.a tag)
    (view : Trial.East R₀ h.trial z₂)
    (span : Trial.EastLow K₀ (L₁.join z₁ z₂) h.trial.b (L₁.resume z₁) (block W l w) Z)
    (link : Group.ToLow K₀ (L₁.join z₁ z₂) L₁.a Z)
    (soft : ((K₀).kind (Z.run.count R₀)).hard=false) : B₀.bulky=false := by
  have hit := h.fromHigh f b west view span link
  have data := PanelRead.area P N reserve letter s f b
  have moved := west.splice (L₁.western R₀ z₁ z₂)
  have y : w.face.age N.s=Z.y := by rw [span.same];exact h.asRight.age
  rcases moved.select span.east.good link with short|⟨l',γ,valid,name,x,_⟩
  · have ok : (Sender.short (M:=N) Z.x).valid := by
      have := data.early
      exact ⟨by omega,by omega⟩
    have cnt := data.contact span.east.good (tgt:=.long w) ok h.right (Sender.literal ..) y
    exact hit.oneSide cnt rfl soft
  have no : (Sender.long (M:=N) l').inc=none := by rw [Sender.inc,name];rfl
  have cnt := data.contact span.east.good (src:=.long l') (tgt:=.long w) valid h.right x y
  exact hit.oneSide cnt no soft

end Issued
end LowSite
end
end GSH.Fixture

