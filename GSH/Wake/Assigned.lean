module

public import GSH.Wake.Birth

@[expose] public section

/-!
When the sender's display is genuine, the physical receipt
already has the appropriate displacement witness. No equal
history at unrelated sources is presupposed.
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

local notation "later" => output (W:=W) (w:=w) ask f feed


include h

theorem honest (small : length≤80*(ground N reserve).base)
    (valid : Wake.Supported length δ₀ (feed title)) :
    Wake.Ready length δ₀ W.slice.shift later := by
  unfold output
  rw [h.toDelivered.right_title]
  exact W.slice.completed T _ ask small valid

theorem recognized (small : length≤80*(ground N reserve).base) (tail : Word A) :
    (G₀.transfer (Wake.port length δ₀ ask)).seen (h.birth ask f feed tail).toCursor
      (Wake.earlier length δ₀ W.slice.shift later) :=
  Wake.visible ask W.slice.shift later (h.future_well s f b small tail)

theorem result (small : length≤80*(ground N reserve).base)
    (valid : Wake.Supported length δ₀ (feed title))
    (fits : Fits k s) (prepared : Hot.Prepared Y₀ T δ₀)
    (view : Trial.East R₀ h.trial w₂) :
    Agreed.measure Y₀ (Wake.port length δ₀ ask).gate f feed w (h.trial.apply w₂) (block W l w)
      (place K₀ (h.division.applied view).good.1).prior=
    (δ₀.C.act (Wake.earlier length δ₀ W.slice.shift later),(h.birth ask f feed w₂).value) := by
  rw [(h.honest (ask:=ask) (f:=f) small valid).equal]
  change _=later
  unfold output
  rw [h.toDelivered.right_title]
  exact h.exit fits prepared _ f feed view

end Issued
end LowSite
end
end GSH.Fixture

