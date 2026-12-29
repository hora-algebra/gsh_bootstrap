module

public import GSH.Mixed.Command

@[expose] public section

/-!
A previous site has a bounded reverse ordinal among all sites
before the landing. This ordinal uniquely identifies it,
including across a long interval of zero cost.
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

theorem rank_backwards (old : Alive P i) (before : i<j) (live : j<P.bound)
    (limit : j≤q) :
    P.rank δ (P.clock δ j) q<P.rank δ (P.clock δ i) q := by
  induction limit with
  | refl =>
    have z : P.rank δ (P.clock δ j) j=0 :=
      earlier_rank (k:=0) (Nat.le_of_lt live) (Nat.le_refl _)
    rw [z]
    have e := P.rank_mono δ (P.clock δ i) before
    rw [Line.rank_succ,ite_eq_left ⟨old.2,Nat.le_refl _⟩] at e
    omega
  | @step q l ih =>
    rw [Line.rank_succ,Line.rank_succ]
    split
    · next y =>
      rw [ite_eq_left ⟨y.1,Nat.le_trans (P.ordered δ (Nat.le_of_lt before)) y.2⟩];omega
    omega

def NamedPast (P : Line) (δ i q : Nat) (a : Rank p) :=
  Alive P i ∧ Alive P q ∧ i<q ∧ P.slot δ i q=a.val+2

namespace NamedPast

theorem unequal (h : NamedPast P δ i q a) (e : NamedPast P δ j q a) (l : i<j) : False := by
  have x := rank_backwards (δ:=δ) h.1 l e.1.1 (Nat.le_of_lt e.2.2.1)
  have y := h.2.2.2.trans e.2.2.2.symm
  unfold Line.slot at y
  omega

theorem unique (h : NamedPast P δ i q a) (e : NamedPast P δ j q a) : i=j :=
  Nat.le_antisymm (Nat.le_of_not_gt (e.unequal h)) (Nat.le_of_not_gt (h.unequal e))

theorem transfer (h : NamedPast P δ i q a) (k : P.Exposed Q q) :
    NamedPast Q δ i q a := by
  have w := Nat.le_of_lt h.2.2.1
  refine ⟨⟨Nat.lt_of_le_of_lt w k.other, (k.same _ w).symm.trans h.1.2⟩,
    ⟨k.other,(k.same _ (Nat.le_refl _)).symm.trans h.2.1.2⟩,h.2.2.1,?_⟩
  rw [←k.slot h.2.1.2 w (Nat.le_refl _)]
  exact h.2.2.2

end NamedPast

theorem Timing.namedPast (h : Timing good Y) (δ : Nat) (a : Rank p) :
    Arc (fun t i q => good t ∧ NamedPast (Y t) δ i q a) := by
  apply ((h.live.current.left.two Arc.positive And).two (h.ordinal δ 0 (a.val+2)) And).iff
  intro t i q _ _
  exact ⟨fun ⟨⟨⟨g,b⟩,l⟩,⟨_,k⟩,v⟩ => ⟨g,b,k,l,v.symm⟩,
    fun ⟨g,b,k,l,v⟩ => ⟨⟨⟨g,b⟩,l⟩,⟨g,k⟩,v.symm⟩⟩

end
end GSH.Mixed.Cold
