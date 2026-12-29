module

public import GSH.Mixed.VGift

@[expose] public section

set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Geom.Tape Avoider GSH.Recall
open scoped Classical
noncomputable section
variable {α β M D V : Type} {d L : Nat} {g : RawScale} {s : GSH.Sites.Scale}

open GSH.Incidence GSH.Mixed.PacketSpec
variable {p : Param} {U : GSH.Beacon.Tables p} {n b : Nat}
  {D₀ : GSH.Beacon.Ports U n} {Aux : Type}
  {T : Action α M V} {R : Raw α g} {C : Code α M}
  {F : Almanac T R s C L (Record D₀ M V b Aux)}
  {w v : Journal α M (Record D₀ M V b Aux) g.d}
  {i j k q r m : Nat}

open Journal Hot
variable {t t' x y : Incidence.Program α M V D₀ b Aux g.d}

variable {J : Dispatching F} {E : Ledger F} {A : AuditCap α M (Record D₀ M V b Aux) g.d}
    {u : Start p M V} {d₀ : Bid p M V}
variable {B : Stored p M V} {r₀ : Claim p M V A}
    {X : Type} {phi : AnswerKey p M V A → Incidence.Program α M V D₀ b Aux g.d →
      Incidence.Program α M V D₀ b Aux g.d → X}

variable {S S₁ S₂ : RegisterState α M V D₀ b Aux g.d} {z₀ : Mandate p M V}

namespace Dossier

variable {a c z : PortRef α M V D₀ b Aux g.d}
    {o : Ticket p M V} {d₁ : Bid p M V}

variable {l left right t₀ x₀ y₀ u₀ : Incidence.Program α M V D₀ b Aux g.d}
    {name : VName p} {π : LowPlan p M V}
    {z₀' z₁ z₂ : V} {age : Age p} {letter : RightPacket p M V}
    {price : M → V} {slot₀ slot₁ i₀ j₀ q₀ q₁ k₀ h : Nat}
    {post : Option Nat} {action : HAction p M V}
    {read : ((J.press E A phi).agenda.queries L).Reader}

variable {v' w' : Journal α M (Record D₀ M V b Aux) g.d}
    {cap j' l' m' r' q' a₀ l₀ : Nat}
variable {slot : Nat} {explicit : Explicit p M V} {Δ : Int} {goal : Pay.Goal}
    {recent : Recent p} {m₀ m₁ : Message p} {«recall» : PacketSpec.Recall p M V}
    {row : Row p} {src : Beacon.Past p} {f : Residual p M V}
    {packet : Pay.Packet (Content p M V)}
    {key key' dest key₀ N : Nat}

variable {e : Nat}

variable {place : Position p} {r₁ : Nat}

theorem VPath.through (way : VPath F w r i h)
    (early : r≤q) (late : q≤i) (seen : Attend (F.changed w) q) :
    ∃ e, VPath F w r q e ∧ e≤h := by
  obtain ⟨z,read⟩ := way.read
  have lo : block (F.changed w) r≤block (F.changed w) q := Line.label_mono _ early
  have hi : block (F.changed w) q≤block (F.changed w) i := Line.label_mono _ late
  have := way.ticks
  exact ⟨block (F.changed w) q-block (F.changed w) r,
    VPath.of_ticks read way.pending seen early (by omega),by omega⟩

theorem VPath.after (way : VPath F w r i h)
    (size : h≤p.L.d) (late : vCap F w a₀<i) : a₀<r := by
  apply Nat.lt_of_not_ge
  intro bad
  rw [←way.step,vCap] at late
  exact Nat.not_le_of_gt late (Nat.le_trans (Chart.order_time _ size _)
    (Chart.order_start _ bad _))

theorem VRange.through (range : VRange F l t k q)
    (enough : 100*(m+3)+3000<p.L.d)
    (text : erase w=l++t)
    (after : headAt l+Tape.prospect s k t<r)
    (way : VPath F w r q i) :
    ∃ name : VName p, name.rank=none ∧ i<name.count.val ∧ VAddress F l t k q m name := by
  obtain ⟨z,read⟩ := way.read
  have post := (Almanac.post_valid read).2.2.1
  have leg := way.step
  rw [text] at post leg
  rcases Nat.eq_or_lt_of_le way.early with rfl|before
  · have zero : i=0 := by have := way.ticks;omega
    obtain ⟨n,path⟩ := (F.line (l++t)).chart.reaches
      ((F.line (l++t)).must range.live post) (Nat.le_of_lt after)
    obtain ⟨name,rank,_,ok⟩ := range.on_orbit enough path
    exact ⟨_,rank,by have := ok.counted;omega,ok⟩
  exact range.posted enough after before post leg


end Dossier
end
end GSH.Mixed.Cold

