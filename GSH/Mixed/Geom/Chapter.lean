module

public import GSH.Mixed.Geom.PairedEnds
public import GSH.Mixed.Geom.FrameTail
public import GSH.Relocation.Link

@[expose] public section

/-! Cuts after a high slot truncate real declarations at the next seal
and may change the history. The frames following that high slot
retain their exact data including history-independent tails. -/
set_option autoImplicit false
namespace GSH.Relocation
open GSH.Avoider GSH.Recall GSH.Mixed GSH.Mixed.Geom Geom.Tape GSH.Mixed.Cold
open scoped Classical
noncomputable section

variable {A M V Y : Type} {L : Nat} {g : RawScale} {T : Action A M V}
    {R : Raw A g} {s : GSH.Sites.Scale} {C : Code A M}
    {t u v w l r l' r' : Geom.Tape A M Y g.d} {a b i j k n m p₀ q z : Nat}
    {F : Almanac T R s C L Y} {f : Frame A M Y g.d}
    {i' j' k' q' n' m' fore aft : Nat}

open Dispatch PacketSpec Settling Assimilation Rejoin Incidence
variable {p : Param} {H E : Type}
    {K : Dispatch.Service T p} {P : Pinning.Config E K.n K.τ}
    {S : Dispatch.Station K P}
    {ψ : In p V} {φ : Out p M V} {msg : HName p} {post post' : Option Nat}
    {x x' : Nat} {Aux : Type} {a₀ : Beacon.Tables p} {l₀ : Nat}
    {D : Beacon.Ports a₀ l₀} {F₀ : Almanac T R s C L (Record D M V b Aux)}
    {t₀ v₀ u₀ w₀ : Program A M V D b Aux g.d}
    {G₀ : Board K H (Record D M V b Aux) g.d}
open Bidding Beacon Mix.Microscopic
variable {γ : Orbit.Lamp A} {Z₀ : D.E.Coarse γ.k}
    {a₁ a₂ c₁ c₂ d₀ d₁ : PortRef A M V D b Aux g.d}
    {h r₀ cut cut' : Nat} {δ₀ ζ : Int} {mark mark' : Int → Prop}
    {log : Journal A M (Record D M V b Aux) g.d} {miss : Nat → Prop}
    {H₀ : Bidding.Screen t₀ L} {goal : D.Item}

variable {t₁ v₁ u₁ w₁ z₀ z₁ : Program A M V D b Aux g.d}
  {u₂ v₂ t₂ u₃ v₃ t₃ : Program A M V D b Aux g.d}
  {log' : Journal A M (Record D M V b Aux) g.d}
  {i₁ j₁ k₁ q₁ n₁ m₁ i₂ j₂ k₂ q₂ n₂ m₂ a' b' r₁ r₂ r₃ : Nat}
  {f₀ f₁ : Frame A M (Record D M V b Aux) g.d}
  {c₀ c₃ a₃ : PortRef A M V D b Aux g.d}
  {a₁' a₂' c₁' c₂' : PortRef A M V D b Aux g.d}

open GSH.Fixture


variable {P₃ Q Z X P₄ Q' Z' : Program A M V D b Aux g.d}


/-- Actual spelling of a restarted episode at the given high visit. -/
def Chapter (L : Nat) (t u : Program A M V D b Aux g.d) (n m i : Nat) : Prop :=
  ∃ P Q Z, t=P++Q ∧ u=Z++(cutSeal Q).1 ∧ n=headAt P ∧ m=headAt Z ∧
    Base L P Q i ∧ History L Z

/-- No previous hard declaration in the remaining part of the episode. -/
def OpenTo (L : Nat) (t : Program A M V D b Aux g.d) (i y : Nat) :=
  ∀ ⦃a : PortRef A M V D b Aux g.d⦄, a.Known L t → i≤a.output → a.output<y →
    a.kind.hard=false

namespace Chapter
variable (chapter : Chapter L t₀ u₀ n m i)
include chapter

theorem original (pos : 0<L) (early : n<i) (align : i+m=q+n)
    (known : a₁.Known L u₀) (later : q≤a₁.output) :
    ∃ a : PortRef A M V D b Aux g.d, a.Known L t₀ ∧ a.Shift a₁ n m ∧ i≤a.output ∧ OpenTo L t₀ i a.output := by
  obtain ⟨P,Q,Z,rfl,rfl,rfl,rfl,base,_⟩ := chapter
  obtain ⟨low,k⟩ := Spot.crop known base.right.split.1 (by omega) pos
  let a : PortRef A M V D b Aux g.d :=
    ⟨a₁.data,headAt P+(a₁.input-headAt Z),headAt P+(a₁.output-headAt Z)⟩
  have keep : a.Known L (P++(cutSeal Q).1) := k.put P
  have whole := extend_port keep (cutSeal Q).2
  rw [List.append_assoc,combined] at whole
  have eq : a.output+headAt Z=a₁.output+headAt P := by simp only [a];omega
  refine ⟨a,whole,⟨rfl,?_,eq⟩,by omega,?_⟩
  · simp only [a]
    omega
  have hi := keep.long.2.1
  rw [head_advance] at hi
  exact fun _ x y z => Joining.soft_prefix hi x (by omega) z

theorem limit (pos : 0<L) (known : a₁.Known L t₀) (openTo : OpenTo L t₀ i a₁.output) :
    a₁.output+m≤headAt u₀+n := by
  obtain ⟨P,Q,Z,rfl,rfl,rfl,rfl,base,_⟩ := chapter
  have zone : SoftZone L (P++Q) (headAt P) a₁.output := by
    intro a x y z
    rcases Nat.lt_or_ge a.output i with k|k
    · exact base.clear x y k
    exact openTo x k z
  rw [head_advance]
  have := zone.cut base.right pos known.long.2.1
  omega

end Chapter
end
end GSH.Relocation


