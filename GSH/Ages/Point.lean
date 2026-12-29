module

public import GSH.Ages.Raw

@[expose] public section

/-!
A complete residue modulo the pad is determined by the
ordinary weight, checksum, comparison integer and stage.
No positive number of pads is ever communicated.
-/
set_option autoImplicit false
namespace GSH.Counter
variable {A D E H : Type} {s : Scale}
    {x y z n m a b u v t r k ξ η : Int}


namespace Scale
variable (s : Scale)

theorem weight_pad (n z : Int) : s.weight (n+z*s.period)=s.weight n := by
  have e : z*s.period=s.M*(z*s.Z*s.J*s.Q) := by unfold period base step;grind
  rw [weight,show n+z*s.period-20*s.C=n-20*s.C+z*s.period by omega,e,
    Int.add_mul_emod_self_left];rfl

theorem check_pad (n z : Int) : s.check (n+z*s.period)=s.check n := by
  have d := Face.check s ⟨n-20*s.C,0,0,0⟩ ⟨0,0,0,0⟩ z
  have e := Face.check s ⟨n-20*s.C,0,0,0⟩ ⟨0,0,0,0⟩ 0
  have w := d.trans e.symm
  simp only [Face.sum,Face.age,Face.pos,Int.mul_zero,Int.add_zero,Int.zero_mul] at w
  rw [show 10*s.C+(n-20*s.C)+10*s.C=n by omega] at w
  exact w

theorem comp_pad (n z : Int) : s.comparison (n+z*s.period)=s.comparison n := by
  rw [comparison,(s.padStep n z).1,Int.add_mul_emod_self_left];rfl

theorem decays (n : Int) :
    s.weight (n%s.period)=s.weight n ∧ s.check (n%s.period)=s.check n ∧
    s.comparison (n%s.period)=s.comparison n := by
  have h := Int.emod_add_ediv_mul n s.period
  exact ⟨(s.weight_pad _ _).symm.trans (congrArg s.weight h),
    (s.check_pad _ _).symm.trans (congrArg s.check h),
    (s.comp_pad _ _).symm.trans (congrArg s.comparison h)⟩

theorem unique_coordinate
    (w : s.weight n=s.weight m) (c : s.check n=s.check m)
    (d : s.comparison n=s.comparison m) (t : s.theta n=s.theta m) : n=m := by
  have p : s.comparison n+s.J*s.theta n=s.index n := Int.emod_add_mul_ediv ..
  have q : s.comparison m+s.J*s.theta m=s.index m := Int.emod_add_mul_ediv ..
  rw [d,t,q] at p
  have h := s.recover n
  rw [w,c,←p,← s.recover] at h
  exact h

theorem periodic (n m : Int) :
    n%s.period=m%s.period ↔
      s.weight n=s.weight m ∧ s.check n=s.check m ∧
      s.comparison n=s.comparison m ∧ s.stage n=s.stage m := by
  constructor
  · intro h
    obtain ⟨a,b,c⟩ := s.decays n
    rw [h,(s.decays m).1] at a
    rw [h,(s.decays m).2.1] at b
    rw [h,(s.decays m).2.2] at c
    exact ⟨a.symm,b.symm,c.symm,by rw [s.stage_mod n,h,←s.stage_mod]⟩
  · rintro ⟨a,b,c,d⟩
    obtain ⟨k,e⟩ := Mix.Residues.difference d
    have f : n=m+k*s.period := s.unique_coordinate
      (by rw [s.weight_pad,a]) (by rw [s.check_pad,b])
      (by rw [s.comp_pad,c]) (by rw [(s.padStep _ _).2,e])
    rw [f,Int.add_mul_emod_self_right]

theorem small_coordinate (lo : 0≤r) (hi : r<s.W) :
    s.weight r=s.M-20*s.C+r ∧ s.stack r= -1 ∧
    s.check r=(-1-10*(s.M-20*s.C+r)-s.Q/2)%s.Q ∧ s.index r= -1 ∧
    s.comparison r=s.J-1 ∧ s.theta r= -1 ∧ s.stage r=s.Z-1 := by
  have := s.wc
  have := s.cp
  have := s.gate.middle
  have := s.gate.high
  have := s.jp
  have := s.zp
  have e : s.stack r= -1 ∧ s.weight r=s.M-20*s.C+r :=
    (Int.ediv_emod_unique s.mp).mpr ⟨by omega,by omega,by omega⟩
  have d : s.delta r= -1-10*(s.M-20*s.C+r)-s.Q/2 := by
    rw [delta,e.1,e.2]
  have c : s.index r= -1 := by
    rw [index,d]
    apply Int.le_antisymm
    · rw [Int.ediv_le_iff_le_mul s.qp];omega
    · rw [Int.le_ediv_iff_mul_le s.qp];omega
  have u : s.theta r= -1 ∧ s.comparison r=s.J-1 :=
    (Int.ediv_emod_unique s.compPos).mpr ⟨by omega,by omega,by omega⟩
  refine ⟨e.2,e.1,by rw [check,d],c,u.2,u.1,?_⟩
  exact ((Int.ediv_emod_unique (q:=-1) s.turns).mpr ⟨by omega,by omega,by omega⟩).2

end Scale
end GSH.Counter

