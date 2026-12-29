module

public import GSH.Mixed.Geom.Chapter

@[expose] public section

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

namespace Chapter
variable (chapter : Chapter L t₀ u₀ n m i)
include chapter

set_option maxHeartbeats 1200000 in
theorem episode (pos : 0<L) (early : n<i) (known : a₁.Known L t₀)
    (later : i≤a₁.output) (openTo : OpenTo L t₀ i a₁.output) (yes : EndsAt t₀ a₁ v₀) :
    ∃ a : PortRef A M V D b Aux g.d, a.Known L u₀ ∧ a₁.Shift a n m ∧
      EndsAt u₀ a (if a₁.kind.hard then [] else (cutSeal v₀).1) := by
  have hi := chapter.limit pos known openTo
  obtain ⟨P,Q,Z,rfl,rfl,rfl,rfl,base,_⟩ := chapter
  rw [head_advance] at hi
  unfold EndsAt at yes
  rcases yes.split with ⟨_,seen,_⟩|seen
  · have := seen.bounds
    unfold headAt width at *
    omega
  obtain ⟨d⟩ := seen.display base.right
  have active : d.frame.kind≠.passive := by rw [←d.kind];exact known.long.2.2
  have moved : ActiveFrame L (P++Q) (P++d.pre) d.frame v₀ :=
    ⟨by simpa only [List.append_assoc] using congrArg (fun w => P++w) d.eq,
      active,d.valid⟩
  have date : endAt (P++d.pre) d.frame=a₁.output := by
    have := d.place
    rw [endAt,head_advance]
    unfold endAt headAt width at *
    omega
  have id := known.same (Cove.known active d.valid moved.text) pos date.symm
  have none : seals d.pre=0 := by
    have h : headAt d.pre<headAt (cutSeal Q).1 := by
      have ht := moved.length
      rw [head_advance] at ht
      omega
    have e : headAt (cutSeal Q).1=headAt (cutSeal (d.pre++d.frame.emit++v₀)).1 :=
      congrArg (fun w => headAt (cutSeal w).1) d.eq
    apply Joining.blank_before (w:=d.frame.emit++v₀)
    rw [←List.append_assoc,←e]
    exact h
  have spell : Z++(cutSeal Q).1=Z++d.pre++d.frame.emit++PortFront.remaining d.frame v₀ := by
    refine (congrArg (fun w => Z++(cutSeal w).1) d.eq).trans ?_
    rw [List.append_assoc d.pre,Tape.clear none]
    change Z++(d.pre++(cutSeal (d.frame.emit++v₀)).1)=_
    rw [PortFront.first_seal]
    simp only [List.append_assoc]
  refine ⟨_,Cove.known active d.valid spell,?_,?_⟩
  · refine ⟨by have h := congrArg PortRef.data id;exact h,?_,?_⟩
    · have := congrArg PortRef.input id
      change a₁.input=headAt (P++d.pre) at this
      change a₁.input+headAt Z=headAt (Z++d.pre)+headAt P
      rw [head_advance] at this ⊢
      omega
    change a₁.output+headAt Z=endAt (Z++d.pre) d.frame+headAt P
    rw [endAt,head_advance] at date ⊢
    omega
  have e : (if a₁.kind.hard then [] else (cutSeal v₀).1)=PortFront.remaining d.frame v₀ := by
    rw [PortFront.remaining,←d.kind]
  exact e.symm ▸ (show EndsAt (Z++(cutSeal Q).1) (Cove.name (Z++d.pre) d.frame)
    (PortFront.remaining d.frame v₀) from finish_here spell)

end Chapter
end
end GSH.Relocation


