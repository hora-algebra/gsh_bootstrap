module

public import GSH.Mixed.Geom.WestUnique

@[expose] public section

/-! A single threshold and period for the arithmetic part of
the old-site test. Neither depends on the age clock. -/
set_option autoImplicit false
namespace GSH.Mixed.Geom.West
open GSH.Avoider GSH.Dispatch GSH.Pilot GSH.Mix GSH.Mix.Residues
open scoped Classical
noncomputable section

variable {α M V E I : Type} {T : Action α M V}
    {p : PacketSpec.Param} {K : Service T p} {P : Pinning.Config E K.n K.τ}
    {S : Station K P} {num step u e w z : Int} {reg : Registry I num S.F.N}
    {s : GSH.Sites.Scale} {A : GSH.Recall.Line}
    {d d' c i j : Nat} {l m : S.tag}

theorem Lift.same {h : I} (a : Guards.Lift reg.book reg.m e h u)
    (same : e%reg.width=z%reg.width) : Guards.Lift reg.book reg.m z h u := by
  have k : reg.book.order ∣ reg.width := Int.dvd_mul_right ..
  have d (x : I) : reg.m x ∣ reg.width :=
    Int.dvd_trans (mulAll.factor (reg.all x)) (Int.dvd_mul_left ..)
  refine ⟨⟨?_,(down same.symm (d h)).trans a.localRead⟩,
    fun x ne => (down same.symm (d x)).trans (a.foreign x ne)⟩
  obtain ⟨v,lo,hi⟩ := a.global
  obtain ⟨q,eq⟩ := difference (down same.symm k)
  exact ⟨v-q,by rw [Int.sub_mul];omega,by rw [Int.sub_mul];omega⟩

theorem Drive.shift (ready : Ready S s step) (short : min d step.toNat=min d' step.toNat)
    (res : (d:Int)%(step*reg.width)=(d':Int)%(step*reg.width))
    (a : Drive S reg step d l) : Drive S reg step d' l := by
  by_cases small : (d:Int)<step
  · rw [show d'=d by omega]
    exact a
  obtain ⟨u,e,lw,_,x,ok⟩ := a
  obtain ⟨k,h⟩ := difference res.symm
  have mon := ready.length lw
  have pos : e≠0 := by
    intro e0
    rw [e0,Int.zero_mul] at x
    omega
  let z := e+k*reg.width
  have y : (d':Int)=u+z*step := by
    unfold z
    rw [h,x,Int.add_mul,Int.mul_assoc k,Int.mul_comm reg.width step,Int.add_assoc]
  have high : 0<z := by
    apply Int.lt_of_not_ge
    intro bad
    have low := Int.mul_le_mul_of_nonneg_right bad (Int.le_of_lt ready.pos)
    rw [Int.zero_mul] at low
    omega
  obtain ⟨h',act⟩ := ok pos
  exact ⟨u,z,lw,Int.le_of_lt high,y,fun _ => ⟨h',
    Lift.same (reg:=reg) act (Int.add_mul_emod_self_right e k reg.width).symm⟩⟩

theorem drive_congr (ready : Ready S s step) (short : min d step.toNat=min d' step.toNat)
    (res : (d:Int)%(step*reg.width)=(d':Int)%(step*reg.width)) :
    Drive S reg step d l ↔ Drive S reg step d' l :=
  ⟨Drive.shift ready short res,Drive.shift ready short.symm res.symm⟩

end
end GSH.Mixed.Geom.West
