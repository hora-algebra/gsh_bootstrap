module

public import GSH.Mixed.BeforeHit

@[expose] public section

/-!
Two positions on the current unspent piece determine the
proposed recent history, with genuine intervening visit times
and at most one early edge. The second position may be the hit
itself. Invalid proposals do not cancel the payment.
-/
set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Geom.Tape Avoider GSH.Recall
open scoped Classical
noncomputable section
variable {α β M D V : Type} {d L : Nat} {g : RawScale} {s : GSH.Sites.Scale}

open GSH.Mixed.PacketSpec
variable {T : Action α M V} {R : Raw α g} {C : Code α M}
    {F : Almanac T R s C L D} {q i j k r m n δ : Nat}
    {t u : Tape α M D g.d} {w v : Journal α M D g.d}
    {p : Param} {P Q : Line} {a : Rank p}
    {good : Tape α M D d → Prop} {Y : Tape α M D d → Line}

variable {h : Recent p}
def RankTrace (P : Line) (δ : Nat) (h : Recent p) (r i j q : Nat) :=
  r<i ∧ i<j ∧ j≤q ∧ Intro P δ h i q ∧ Restart P δ h j q ∧
  ∃ k : Fin p.hist, P.earlier i j=k.val+1 ∧ P.chart.step j (p.hist-(k.val+1))=q

namespace RankTrace
variable {i' j' : Nat} (h₀ : RankTrace P δ h r i j q)
include h₀

theorem unique (other : RankTrace P δ h r i' j' q) : i=i' ∧ j=j' :=
  ⟨h₀.2.2.2.1.unique other.2.2.2.1,h₀.2.2.2.2.1.unique other.2.2.2.2.1⟩

theorem sites : Alive P i ∧ Alive P j ∧ Alive P q := by
  obtain ⟨_,_,_,⟨_,_,x,y,_⟩,m,_⟩ := h₀
  unfold Restart at m
  split at m
  · exact ⟨x,m.1.symm ▸ y,y⟩
  exact ⟨x,m.1,y⟩

theorem transfer (k : P.Exposed Q q) : RankTrace Q δ h r i j q := by
  obtain ⟨a,b,c,e,f,n,m,g⟩ := h₀
  refine ⟨a,b,c,e.transfer k,f.transfer k,n,?_,?_⟩
  · rwa [←k.earlier (f:=i) (y:=j) (.inl rfl) (by omega)]
  exact ((k.orbit (.inl rfl) _).eq (Nat.le_of_eq g)).symm.trans g

end RankTrace
end
end GSH.Mixed.Cold
