module

public import GSH.Mixed.Geom.MixedJoin

@[expose] public section

/-! Extend literal periodic substrings to actual maximal raw
supports. The initial witness need not contain an aligned gap.
For aligned starts the exact copy index is recovered. -/
set_option autoImplicit false
namespace GSH.Mixed.Geom
open GSH.Avoider GSH.High GSH.Mix.Period
open scoped Classical
noncomputable section

variable {α M V D D' : Type} {L : Nat} {g : RawScale} {T : Action α M V}
  {R : Raw α g} {s : GSH.Sites.Scale} {C : Code α M}
  {A : Timeline T R s C L D} {K : Control R} {w : Word α}
  {t u v : Tape α M D g.d} {F : Run α} {p : Prior} {i j x z : Nat}

namespace Run
variable {u v : Line α} {a b q : Nat}

theorem extend_left (match' : Same a b u v) :
    ∃ x : Nat, x≤a ∧ Same x b u v ∧ (0<x → u (x-1)≠v (x-1)) := by
  induction a with
  | zero => exact ⟨0,Nat.le_refl _,match',by intro;omega⟩
  | succ a ih =>
    by_cases e : u a=v a
    · have added : Same a b u v := by
        intro i hi lo
        by_cases z : i=(a:Int)
        · rw [z,e]
        exact match' _ (by omega) lo
      obtain ⟨x,l,h,k⟩ := ih added
      exact ⟨x,by omega,h,k⟩
    · exact ⟨_,Nat.le_refl _,match',fun _ => by simpa using e⟩

theorem extend_right {b : Nat} (match' : Same a b u v) (room : b≤x) :
    ∃ y : Nat, b≤y ∧ y≤x ∧ Same a y u v ∧ (y<x → u y≠v y) := by
  by_cases more : b<x
  · by_cases e : u b=v b
    · have added : Same a (b+1:Nat) u v := by
        intro i hi lo
        by_cases z : i=(b:Int)
        · rw [z,e]
        exact match' _ hi (by omega)
      obtain ⟨y,l,r,h,k⟩ := extend_right added (show b+1≤x by omega)
      exact ⟨y,by omega,r,h,k⟩
    · exact ⟨b,Nat.le_refl _,room,match',fun _ => e⟩
  · exact ⟨b,Nat.le_refl _,room,match',fun lt => (more lt).elim⟩
termination_by x-b

theorem maximal (inside : a≤b) (bound : b≤w.length) (small : q≤g.d)
    (least : Least q u) (match' : Same a b (line R.letter w) u) :
    ∃ F : Run α, F.lo≤a ∧ b≤F.hi ∧ F.q=q ∧ F.f=u ∧
      R.Support w F.lo F.hi F.q F.f := by
  obtain ⟨x,l,h,fail⟩ := extend_left match'
  obtain ⟨y,r,en,h',stop⟩ := extend_right h bound
  exact ⟨⟨x,y,q,u⟩,l,r,rfl,rfl,by exact ⟨by dsimp only;omega,en,small,least,h',fail,stop⟩⟩

theorem support_size (s : R.Support w F.lo F.hi F.q F.f)
    (long : F.lo+L+2*g.d≤F.hi) : F.Yes R w L := by
  have := s.offset
  have := s.small
  have e := Nat.mod_add_div (F.hi-R.first F.f F.q F.lo) F.q
  rw [Nat.mul_comm F.q] at e
  have := Nat.mod_lt (F.hi-R.first F.f F.q F.lo) s.positive
  exact ⟨s,by unfold count Raw.count;omega⟩

theorem large_interval (size : a+L+2*g.d≤b) (bound : b≤w.length) (small : q≤g.d)
    (least : Least q u) (match' : Same a b (line R.letter w) u) :
    ∃ F : Run α, F.lo≤a ∧ b≤F.hi ∧ F.q=q ∧ F.f=u ∧ F.Yes R w L := by
  obtain ⟨F,l,r,per,f,sup⟩ := maximal (by omega) bound small least match'
  exact ⟨F,l,r,per,f,support_size sup (by omega)⟩

theorem index (s : R.Support w F.lo F.hi F.q F.f)
    (start : F.lo≤x) (congruent : (x:Int)%F.q=(R.phase F.q F.f:Int)%F.q) :
    ∃ i, x=F.pos R i := by
  have direct : (F.start R:Int)%F.q=(R.phase F.q F.f:Int)%F.q := by
    simpa [Run.start] using s.aligned 0
  obtain ⟨k,e⟩ := GSH.Mix.Residues.difference (congruent.trans direct.symm)
  have pos : 0≤k := by
    apply Int.le_of_not_gt
    intro below
    have off : F.start R<F.lo+F.q := s.offset.2
    have := Int.mul_le_mul_of_nonneg_right (show k≤(-1:Int) by omega)
      (Int.natCast_nonneg F.q)
    rw [Int.neg_one_mul] at this
    omega
  refine ⟨k.toNat,?_⟩
  unfold Run.pos
  apply Int.ofNat_inj.mp
  rw [Int.natCast_add,Int.natCast_mul,Int.toNat_of_nonneg pos,e]

theorem indexed (s : R.Support w F.lo F.hi F.q F.f)
    (start : F.lo≤x) (last : x≤F.hi) (congruent : (x:Int)%F.q=(R.phase F.q F.f:Int)%F.q) :
    F.Aligned R x := by
  obtain ⟨i,rfl⟩ := index s start congruent
  refine ⟨i,?_,rfl⟩
  change i≤(F.hi-F.start R)/F.q
  rw [Nat.le_div_iff_mul_le s.positive]
  unfold Run.pos at last
  omega

end Run
end
end GSH.Mixed.Geom
