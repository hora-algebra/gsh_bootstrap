module

public import GSH.Mixed.Geom.LowParallel
public import GSH.Mixed.Geom.LowOrbit

@[expose] public section

/-! The geometric post comparison at a small low receipt, including
the case in which the old post belongs to the inherited history. -/
set_option autoImplicit false
namespace GSH.Mixed.Cold
open GSH.Avoider GSH.Recall GSH.Mixed.Geom Geom.Tape
open scoped Classical
noncomputable section

variable {α M V D : Type} {L : Nat} {g : RawScale} {T : Action α M V}
  {R : Raw α g} {s : GSH.Sites.Scale} {C : Code α M}
  {t u v w l r l' r' : Geom.Tape α M D g.d} {a b i j k n m p q z : Nat}
  {F : Almanac T R s C L D} {f : Frame α M D g.d}


namespace LowParallel
variable (h : LowParallel F l r w k)
include h

theorem stop : F.stop (l++w)+headAt r=F.stop (r++w)+headAt l := h.receiving.stop

theorem limit (old : i≤headAt l+prospect s k w) (within : m≤n) :
    (F.line (l++w)).chart.step i m+headAt r≤
      (F.line (r++w)).chart.step (headAt r+prospect s k w) n+headAt l :=
  h.receiving.bounded (P:=F.P) (o:=F.o (l++w)) (o':=F.o (r++w)) rfl rfl h.rel old within

theorem bounded (old : i≤headAt l+prospect s k w) (within : m≤n)
    (live : (F.line (r++w)).chart.step (headAt r+prospect s k w) n<F.stop (r++w)) :
    (F.line (l++w)).chart.step i m<F.stop (l++w) :=
  h.receiving.alive (P:=F.P) (o:=F.o (l++w)) (o':=F.o (r++w)) rfl rfl h.rel old within live

theorem late_cap (within : m≤n)
    (live : (F.line (r++w)).chart.step (headAt r+prospect s k w) n<F.stop (r++w))
    (ends : F.stop (l++w)≤(F.line (l++w)).chart.step i m) :
    headAt l+prospect s k w<i :=
  Nat.lt_of_not_le (fun e => Nat.not_le_of_gt (h.bounded e within live) ends)

theorem new_post (within : m≤n)
    (later : (F.line (r++w)).chart.step (headAt r+prospect s k w) n+headAt l<
      (F.line (l++w)).chart.step i m+headAt r) :
    headAt l+prospect s k w<i :=
  Nat.lt_of_not_le (fun e => Nat.not_le_of_gt later (h.limit e within))

theorem required (late : prospect s k w<i) (live : headAt l+i<F.stop (l++w))
    (yes : (F.line (l++w)).post (headAt l+i)) :
    (F.line (r++w)).chart.compulsory (headAt r+i) ∧
      ∃ n, (F.line (r++w)).chart.step (headAt r+prospect s k w) n=headAt r+i :=
  h.receiving.compulsory (P:=F.P) (o:=F.o (l++w)) (o':=F.o (r++w))
    rfl rfl h.rel late live yes

theorem witness (late : headAt l+prospect s k w<i)
    (live : i<F.stop (l++w)) (yes : (F.line (l++w)).post i) :
    ∃ z, i+headAt r=z+headAt l ∧ z<F.stop (r++w) ∧ (F.line (r++w)).post z ∧
      (F.line (r++w)).chart.compulsory z ∧
      ∃ n, (F.line (r++w)).chart.step (headAt r+prospect s k w) n=z := by
  let a := i-headAt l
  have eq : i=headAt l+a := by unfold a;omega
  have step : prospect s k w<a := by omega
  have inA : (F.line (l++w)).post (headAt l+a) := by rw [←eq];exact yes
  exact ⟨headAt r+a,by omega,by have := h.stop;omega,
    (h.later step).symm.trans inA,h.required step (by omega) inA⟩

end LowParallel
end
end GSH.Mixed.Cold
