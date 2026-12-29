module

public import GSH.Mixed.Compiled

@[expose] public section

/-!
The directed rank used by a fresh proposal. Its first visible
site and the actual first counting visit need not coincide.
Only the option addressed by that visit is tested.
-/
set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Geom.Tape Avoider GSH.Recall
open scoped Classical
noncomputable section
variable {α β M D V : Type} {d L : Nat} {g : RawScale} {s : GSH.Sites.Scale}

open GSH.Pay (Goal Limits Offer)
variable {P Q : Line} {i j k a q r m δ : Nat} {t : Tape α M D d}

open GSH.Mixed.PacketSpec
variable {p : Param} {T : Action α M V}


theorem Arc.by_equal {X Y : Type} {f : Tape α M D d → Nat → Nat → X}
    {g : Tape α M D d → Nat → Nat → Y}
    (h : Arc f)
    (k : ∀ t i j v a b, i≤j → j≤headAt t → a≤b → b≤headAt v →
      f t i j=f v a b → g t i j=g v a b) :
    Arc g := h.marks.by_equal (fun _ _ _ _ _ _ =>
      k _ _ _ _ _ _ (by simp only [head_advance];omega) (by simp only [head_advance];omega)
        (by simp only [head_advance];omega) (by simp only [head_advance];omega))

theorem Arc.partialMap {B : Type} {r : Tape α M D d → Nat → Nat → Option B}
    (h : Listed B) (k : ∀ b, Arc (fun t i j => r t i j=some b)) : Arc r := by
  apply (families (v:=fun t i j b => r t i j=some b) h k).by_equal
  intro x i j y a b _ _ _ _ e
  exact option_eq (fun v => Iff.of_eq (congrFun e v))

def lineRank (p : Param) (P : Line) (δ i j : Nat) : Option (Rank p) :=
  if P.Visible δ i j ∧ P.slot δ i j ≤ p.B then some (PacketSpec.key p P δ i j)
  else none

theorem lineRank_eq {u : Rank p} :
    lineRank p P δ i j=some u ↔
      P.Visible δ i j ∧ P.slot δ i j=u.val+1 := by
  unfold lineRank
  constructor
  · split
    · next yes =>
      intro h
      obtain rfl := Option.some.inj h
      exact ⟨yes.1,(code_exact (show 1≤P.slot δ i j from Nat.zero_lt_succ _)
        yes.2).symm⟩
    simp
  rintro ⟨h,l⟩
  have k := Nat.succ_le_of_lt u.isLt
  rw [ite_eq_left ⟨h,by omega⟩]
  exact congrArg some (Fin.ext (by simp only [PacketSpec.key,code,l,Nat.add_sub_cancel,
    Nat.mod_eq_of_lt u.isLt]))

theorem lineRank_visible {g₀ : Nat} (m : Ranks p δ g₀) (e : P.Measured δ g₀) (v : P.Visible δ i j) :
    lineRank p P δ i j=some (PacketSpec.key p P δ i j) :=
  lineRank_eq.mpr ⟨v,(key_value m e v).symm⟩

theorem lineRank_stable (p : Param)
    (h : P.Exposed Q q) (pt : P.site q) (lo : i≤q) (hi : j≤q) :
    lineRank p P δ i j=lineRank p Q δ i j := by
  apply option_eq
  intro b
  rw [lineRank_eq,lineRank_eq,h.visible pt hi,h.slot pt lo hi]

section
variable {good : Tape α M D d → Prop} {Y : Tape α M D d → Line}
  {set : Tape α M D d → Nat → Prop} {f : Tape α M D d → Nat → Nat}

def requestedRank (p : Param) (δ : Nat) (Y : Tape α M D d → Line)
    (set : Tape α M D d → Nat → Prop) (f : Tape α M D d → Nat → Nat)
    (t : Tape α M D d) (i j : Nat) :=
  if set t i then lineRank p (Y t) δ (f t i) j else none

theorem rank_valid {v : Rank p} :
    requestedRank p δ Y set f t i j=some v ↔
      set t i ∧ (Y t).Visible δ (f t i) j ∧ (Y t).slot δ (f t i) j=v.val+1 := by
  by_cases h : set t i
  · simp only [requestedRank,h,ite_true,lineRank_eq,true_and]
  simp [requestedRank,h]

theorem Timing.requested (H : Timing good Y) (p : Param) (δ : Nat)
    (h : Arc (fun t i j => set t i ∧ f t i=j))
    (ok : ∀ t i, set t i → good t ∧ i≤f t i) :
    Arc (requestedRank p δ Y set f) := by
  apply Arc.partialMap (Listed.fin _)
  intro b
  apply (h.between (H.slot δ (b.val+1))).iff
  intro t i j _ _
  rw [rank_valid]
  constructor
  · rintro ⟨_,_,_,⟨h,rfl⟩,_,v,e⟩
    exact ⟨h,v,e⟩
  rintro ⟨s,m,e⟩
  exact ⟨_,(ok t i s).2,m.after,⟨s,rfl⟩,(ok t i s).1,m,e⟩

end
end
end GSH.Mixed.Cold
