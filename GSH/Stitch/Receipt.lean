module

public import GSH.Stitch.Applied

@[expose] public section

/-! Incoming state at a preceding low offer. -/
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

variable {small : length≤80*(ground N reserve).base}
    {valid : Wake.Supported length δ₀ (feed title)}


def receipt (ask : Wake.Request δ₀ k.post) (f : Defaults D M V)
    (small : length≤80*(ground N reserve).base)
    (valid : Wake.Supported length δ₀ (feed title)) :
    Wake.Source length δ₀ k.post :=
  ⟨W.slice.used T (Highlights.port N s f b R₀ w₁),
    output (W:=W) (w:=w) ask f feed,(h.honest small valid).supported⟩

include h
theorem seen (view : Trial.East R₀ h.trial w₂)
    (small : length≤80*(ground N reserve).base)
    (valid : Wake.Supported length δ₀ (feed title)) :
    (h.receipt ask f small valid).Sound ask (h.birth ask f feed w₂)
      (Geom.Control.project K₀ (h.trial.apply w₂) T (Highlights.port N s f b R₀ (h.trial.apply w₂))) := by
  refine ⟨?_,_,h.recognized small w₂,Prod.ext (h.honest small valid).equal rfl⟩
  change _=List.append (W.slice.used T (Highlights.port N s f b R₀ w₁)) (h.future s f b w₂)
  have prev := h.ticket.through view (Highlights.port N s f b R₀ w₁)
  have text := (place K₀ (h.division.applied view).good.1).text T
    (Highlights.port N s f b R₀ (h.trial.apply w₂))
  rw [h.future_eq s f b view]
  exact text.trans (congrArg (· ++ _) prev.symm)

end Issued
end LowSite
end
end GSH.Fixture

