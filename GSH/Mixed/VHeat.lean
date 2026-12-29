module

public import GSH.Mixed.VCollect

@[expose] public section

/-! Additional jumps may shorten the individual visits but cannot
decrease the count at the end of the occupied interval. -/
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

variable {a c z : PortRef α M V D₀ b Aux g.d}


variable {q' r' j' i' : Nat} {δ : Int}
    {a' c' z' : PortRef α M V D₀ b Aux g.d}
    {m₀ m₁ : Message p}


theorem Parted.right
    (h : Parted F (attach w t) (attach v t) i j (headAt w) (headAt v))
    (z₁ : Journal α M (Record D₀ M V b Aux) g.d) (same : erase z₁=t) :
    Parted F (w++z₁) (v++z₁) i j (headAt w) (headAt v) := by
  have u := Stamps.append_right w same
  have z := Stamps.append_right v same
  have a := u.observed h.prior.1
  have b := z.observed h.other.1
  refine ⟨?_,h.aligned,?_,?_,(attended_same a (Nat.le_refl _)).mp h.prior,
    (attended_same b (Nat.le_refl _)).mp h.other,?_⟩
  · rw [←u.same,←z.same];exact h.suffix
  · rw [←u.same];exact h.first
  · rw [←z.same];exact h.second
  intro k l
  rw [future (by omega),future (by omega : headAt v<headAt v+k),
    Nat.add_sub_cancel_left,Nat.add_sub_cancel_left]

theorem route_counts {P : Line} {z : Journal α M D d}
    (live : P.chart.step r m<P.bound) : (route P z).chart.step r m≤P.chart.step r m := by
  induction m with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    have yes : P.chart.step r n<P.bound :=
      Nat.lt_trans (P.chart.adv _) live
    have ord := ih yes
    exact Nat.le_trans (route_earlier (Nat.lt_of_le_of_lt ord yes)) (P.chart.mono ord)

theorem Parted.heated
    (h : Parted F w v i j r r')
    (past : 22≤k) (old : E.radius+1≤k)
    (far : (F.line (erase w)).chart.step r k < q)
    (act : Attend (F.changed w) q) (eq : q+r'=q'+r) :
    Rear E w v i j r r' q q' := by
  let P := F.line (erase w)
  let Q := F.changed w
  have live : P.chart.step r k<P.bound := Nat.lt_trans far act.1
  have lo : Q.chart.step r k<q := Nat.lt_of_le_of_lt (route_counts live) far
  have le : r≤q := Nat.le_trans (P.chart.order_time (Nat.zero_le k) _) (Nat.le_of_lt far)
  refine ⟨h,eq,le,?_,?_,act⟩
  · have label : block Q (Q.chart.step r k)=block Q r+k :=
      Q.proceed (Classical.choose_spec h.prior.2) rfl (Nat.lt_trans lo act.1)
    have last : block Q (Q.chart.step r k)≤block Q q := Q.label_mono (Nat.le_of_lt lo)
    unfold Q at label last;omega
  have span := (F.measured _ h.ok).interval_low (show P.site r from h.prior.alive.2) live
  have room := Nat.mul_le_mul_right s.δ past
  have reach := P.ordered s.δ (Nat.le_of_lt far)
  simp only [Almanac.changed,Journal.cost]
  unfold P at span reach
  omega
end
end GSH.Mixed.Cold
