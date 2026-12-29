module

public import GSH.Mixed.Geom.RangeLow

@[expose] public section

/-! Service on small low receipts uses a target chosen only on
the virtual continuation. The eligibility of each actual history
is checked only after the name has been chosen. -/
set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Geom.Tape Avoider GSH.Recall GSH.Incidence GSH.Mixed.PacketSpec
open scoped Classical
noncomputable section

variable {α M V Aux : Type} {p : Param} {U : GSH.Beacon.Tables p} {n b L : Nat}
  {D : GSH.Beacon.Ports U n} {g : RawScale} {T : Action α M V}
  {R : Raw α g} {s : GSH.Sites.Scale} {C : Code α M}
  {F : Almanac T R s C L (Record D M V b Aux)}
  {t u v w l r : Incidence.Program α M V D b Aux g.d}
  {x y i j k q h₀ d i' j' : Nat}


variable {m j₀ i₀ q' : Nat}
  {name : VName p} {address : Line.Name}
  {π : Journal α M (Record D M V b Aux) g.d}

namespace Dossier

structure VRange (F : Almanac T R s C L (Record D M V b Aux))
    (l w : Incidence.Program α M V D b Aux g.d) (k q : Nat) : Prop where
  wf : WellFormed L (l++w)
  live : q<F.stop (l++w)
  site : (F.line (l++w)).site q
  limited : q≤(F.line (l++w)).chart.step (headAt l+Tape.prospect s k w) p.L.d
  far : (F.line (l++w)).clock s.δ (headAt l+Tape.prospect s k w)+p.L.d*s.δ≤
    (F.line (l++w)).clock s.δ q

structure VAddress (F : Almanac T R s C L (Record D M V b Aux))
    (l w : Incidence.Program α M V D b Aux g.d) (k q m : Nat) (name : VName p) : Prop where
  early : headAt l+Tape.prospect s k w<q
  fresh : m≤name.count.val
  counted : 2≤name.count.val
  cap : (F.line (l++w)).Fewer (headAt l+Tape.prospect s k w) p.L.d q
  there : ∀ ⦃r⦄, LowParallel F l r w k →
    (F.line (r++w)).site (headAt r+Tape.prospect s k w) →
    name.applies (F.line (r++w)) s.δ (headAt r+Tape.prospect s k w) (q-headAt l+headAt r) m

namespace VAddress
variable (z : VAddress F l w k q m name)
include z

theorem deliver (same : LowParallel F l r w k)
    (real : (F.line (r++w)).site (headAt r+Tape.prospect s k w))
    (eq : q+headAt r=q'+headAt l) :
    name.applies (F.line (r++w)) s.δ (headAt r+Tape.prospect s k w) q' m := by
  rw [show q'=q-headAt l+headAt r by have := z.early;omega]
  exact z.there same real

theorem active (o : LowPlan p M V) (eq : o.target=some name) : o.fresh m := by
  intro n e
  rw [eq] at e
  rw [←Option.some.inj e]
  exact z.fresh

end VAddress

namespace VRange
variable (h : VRange F l w k q)
include h

theorem cap : (F.line (l++w)).Fewer (headAt l+Tape.prospect s k w) p.L.d q :=
  ((F.line (l++w)).fewer_iff (Nat.le_of_lt h.live)).mpr h.limited

theorem early (enough : 0<p.L.d) : headAt l+Tape.prospect s k w<q := by
  have := Nat.mul_pos enough (F.measured _ h.wf).pos
  have := h.far
  apply Nat.lt_of_not_ge
  intro no
  have := (F.line (l++w)).ordered s.δ no
  omega

theorem room (enough : 100*(m+3)+3000<p.L.d) :
    (F.line (l++w)).clock s.δ (headAt l+Tape.prospect s k w)+
      100*((m+2+1)*s.δ)+3000*s.δ <
      (F.line (l++w)).clock s.δ q := by
  have upper := Nat.mul_lt_mul_of_pos_right enough (F.measured _ h.wf).pos
  rw [Nat.add_mul,Nat.mul_assoc] at upper
  rw [show m+2+1=m+3 from rfl]
  have := h.far
  omega

end VRange
end Dossier
end
end GSH.Mixed.Cold
