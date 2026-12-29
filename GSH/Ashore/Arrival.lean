module

public import GSH.Ashore.Restored
public import GSH.Ashore.Restart

@[expose] public section

/-!
The external state has the exact semantics of a low receiver.
This includes an unlike pair, where the elapsed left part of
the actual frame need not agree with the receiver's donor.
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

namespace Activated
variable {h} (hit : h.Activated z₁ w₂ Z a₃)
    (m : Hot.Task A M (Highlights.Alphabet k s b) k.post Origins e.early.d.toNat)
    (left : Wire A M (Highlights.Alphabet k s b) k.post (ground N reserve).d)
include hit

theorem arrived (good : h.Honest ask f feed)
    (closing : m.front=left++(hit.frame s f b).emit)
    (future : m.rest=hit.source.right T (Highlights.port N s f b R₀ z₁)) :
    ((G₀.real (Wake.port length δ₀ ask).witness).continuation m).atValue ω.now =
      h.birth ask f feed w₂ := by
  have r : (G₀.real (Wake.port length δ₀ ask).witness).restart m=
      .inr (Wake.earlier length δ₀ W.slice.shift resulting) :=
    (Wake.closed _ _ _ closing).trans (congrArg Sum.inr (hit.recalled good))
  rw [Hot.Rules.continuation,Hot.Rules.past,r,future,←hit.future s f b,good.1]
  rfl

theorem after_seal (good : h.Honest ask f feed)
    (path : m.unread=left++(hit.frame s f b).emit++
      hit.source.right T (Highlights.port N s f b R₀ z₁))
    (clear : Geom.Tape.seals left=0) (hard : (hit.frame s f b).kind.hard) :
    ((G₀.real (Wake.port length δ₀ ask).witness).continuation m).atValue ω.now =
      h.birth ask f feed w₂ := by
  have r := Wake.excerpt m left path clear hard
  exact hit.arrived m left good r.1 r.2

end Activated
end Issued
end LowSite
end
end GSH.Fixture

