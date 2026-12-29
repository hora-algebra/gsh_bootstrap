module

public import GSH.Ashore.Readout

@[expose] public section

/-!
These two equations express the ordinary right test. The
receipt may be used as a matched output or, with a different
partner, as the restart at an activated hard.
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

variable {a₃ : Nat} {J₀ : Wake.Source length δ₀ k.post}

local notation "resulting" => output (W:=W) (w:=w) ask f feed


def Honest (_h : W.Issued start α ω post title l w)
    (ask : Wake.Request δ₀ k.post) (f : Defaults D M V) (feed : Y → δ₀.Display) :=
  let z := output (W:=W) (w:=w) ask f feed
  ω.now=z.2 ∧ ∀ i kind payload, kind.right →
    ask i kind payload post=z.1

namespace Activated
variable {h} (hit : h.Activated z₁ w₂ Z a₃)
include hit

theorem recalled (good : h.Honest ask f feed) :
    let t := hit.frame s f b
    (Wake.port length δ₀ ask).witness t.endTrim t.kind t.payload.1 t.payload.2=
      Wake.earlier length δ₀ W.slice.shift resulting := by
  intro t
  change Wake.earlier length δ₀ t.endTrim
    (ask t.endTrim t.kind t.payload.1 t.payload.2,T.zero)=_
  have r := good.2 t.endTrim t.kind t.payload.1 (hit.right s f b)
  rw [show t.payload.2=post from hit.state s f b,r,show t.endTrim=W.slice.shift from hit.stamp s f b]
  rfl

theorem receive (good : h.Honest ask f feed) (issued : h.Fed J₀ ask f feed) :
    let t := hit.frame s f b
    (Wake.port length δ₀ ask).gate.reset t.endTrim t.kind t.payload.1 t.payload.2=
      resulting.1 := by
  intro t
  erw [←Handoff.reinstated]
  exact (congrArg δ₀.C.act (hit.recalled good)).trans
    (h.honest issued.length_ok issued.supported).equal

end Activated
end Issued
end LowSite
end
end GSH.Fixture

