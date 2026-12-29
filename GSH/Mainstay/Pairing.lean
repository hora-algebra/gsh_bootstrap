module

public import GSH.Mainstay.Physical

@[expose] public section

/-!
A paired observation at a physical low arm consists of its
name, the actual geometric division, the left entrance claim
and the common suffix, with a genuine left and right reading
on both realizations.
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
variable {q u v : Int} {N : r.System Y c}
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


structure LowMatch (P : Area k) (N : r.System Y c) (reserve : Nat) (letter : A)
    (w : N.Arm) (w₁ w₂ : Word A) (a₁ a₂ : Nat) (F₁ F₂ : Geom.Run A)
    (p₁ p₂ : Geom.Prior) : Prop where
  paired : RecordView.Linked N w (F₁.count (P.chart N reserve letter))
    (F₂.count (P.chart N reserve letter))
  tails : AlignedTail (P.control N reserve letter) w₁ w₂ a₁ a₂ F₁ F₂
  first : F₁.Ready (P.control N reserve letter) w₁ p₁
  second : F₂.Ready (P.control N reserve letter) w₂ p₂
  entry : entrance F₁ (P.chart N reserve letter) p₁=entrance F₂ (P.chart N reserve letter) p₂
  full : 200≤N.s.theta (F₁.count (P.chart N reserve letter))
  full' : 200≤N.s.theta (F₂.count (P.chart N reserve letter))

namespace LowMatch
variable (h : LowMatch P N reserve letter w w₁ w₂ a₁ a₂ F₁ F₂ p₁ p₂)
include h

theorem controls : Controls K₀ r.W.toNat (F₁.plan K₀ w₁ p₁) (F₂.plan K₀ w₂ p₂) := by
  obtain ⟨e,j⟩ := same_entrance h.first h.second h.entry
  exact RecordView.Linked.controls h.paired h.first.good h.second.good h.full h.full'
    e h.tails.pair.period h.tails.short h.tails.anchor j


theorem known (Y₀ : Meter K₀) (div : Y₀.m∣r.W.toNat) :
    Y₀.index F₁ w₁ p₁=Y₀.index F₂ w₂ p₂ :=
  Prod.ext h.tails.phase (h.controls.code Y₀ div h.paired.modW)

theorem labels (fits : Fits k s) (f : Defaults D M V) (b : Nat) :
    Highlights.labels N s f b R₀ F₁ p₁=Highlights.labels N s f b R₀ F₂ p₂ := by
  unfold Highlights.labels
  rw [h.tails.pair.period]
  exact Highlights.equal f b fits _ h.paired

theorem position : F₁.output K₀ w₁ p₁+a₂=F₂.output K₀ w₂ p₂+a₁ :=
  h.tails.output h.controls

theorem matchings (Y₀ : Meter K₀) (div : Y₀.m∣r.W.toNat) :
    Y₀.Match F₁ w₁ p₁ F₂ w₂ p₂ := by
  have q := h.known Y₀ div
  exact ⟨h.first,h.second,by rw [Area.turn];have := h.full;omega,
    by rw [Area.turn];have := h.full';omega,h.tails.phase,
    Meter.reports h.first.good h.second.good (congrArg Prod.snd q)⟩

end LowMatch
end
end GSH.Fixture

