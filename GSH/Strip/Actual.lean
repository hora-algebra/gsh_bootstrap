module

public import GSH.Strip.Distant

@[expose] public section

/-! The actual first marked branch. Its name does not have
to select a canonical period. The physical position is
nevertheless uniquely determined. -/
set_option autoImplicit false
namespace GSH.Strip
open Mixed Mixed.Cold Mixed.Geom Mixed.Geom.Tape Mixed.PacketSpec Avoider Recall
open scoped Classical
noncomputable section
variable {A M V Y H E : Type} {T : Action A M V} {p : Param}
    {s : GSH.Sites.Scale} {g : RawScale} {R : Raw A g} {C : Code A M}
    {d L i j q r k z n : Nat} {F : Almanac T R s C L Y}
    {K : Dispatch.Service T p} {P : Pinning.Config E K.n K.τ}
    {S : Dispatch.Station K P} {t u : Tape A M Y g.d}
    {x y e : Int}
open Dispatch Mix.Residues
variable {step m w α β u₁ u₂ : Int} {a a' c c' : S.tag}
open Mix.Tiles Survey
variable {h : H} {f : High.Line A} {z₀ u₀ s₀ : Int}
variable {X : Type} {b len cap : Nat} {J : Survey.Reading F X}
    {v : Input A M X s g}
variable {y₀ : Seed s g}
variable {give : Point s g len → H}

theorem near_yes (wide : len≤n) (lo : i≤r) (hi : r≤i+len) (endAt : r≤headAt t)
    (d : MarkedAt T R t i r) :
    ∃ v α, locate len b step (J.input n cap m t i)=some (v,α,F.seam t r) ∧
    α%step=((r:Int)-i)%step ∧ path (T:=T) (R:=R) t i (route v)=r := by
  have ex : ∃ z : Fin (len+1), Near (J.input n cap m t i) z := by
    refine ⟨⟨r-i,by omega⟩,(near_iff wide).mpr ?_⟩
    change MarkedAt T R t i (i+(r-i))
    rwa [Nat.add_sub_of_le lo]
  have eq := d.unique ((near_iff wide).mp ex.choose_spec) lo (by omega)
  rw [locate,dite_eq_left ex]
  have atSeam : (pocket F n t i).bare (ex.choose.val : Int)=F.seam t r := by
    rw [bare_at (F:=F) (t:=t) (i:=i) (k:=ex.choose.val)
      (n:=n) (by omega) (by omega),←eq]
  refine ⟨.inl ex.choose,(ex.choose.val : Int),?_,?_,?_⟩
  · exact congrArg (fun c => some ((.inl ex.choose : Point s g len), (ex.choose.val : Int), c)) atSeam
  · rw [show (ex.choose.val:Int)=(r:Int)-i by omega]
  · simp only [route,path]
    omega

theorem far_yes (wide : len≤n) (pre : Geom.Unmarked (Tape.observed T R t) i (i+len+1))
    (large : step≤2*(cap:Int)) (early : b≤s.R) (pos : 0<q) (small : q≤g.d)
    (d : Distant F t i b q r step) (div : step∣m) :
    ∃ v α, locate len b step (J.input n cap m t i)=some (v,α,F.seam t r) ∧
    α%step=((r:Int)-i)%step ∧ path (T:=T) (R:=R) t i (route v)=r := by
  let y : Seed s g := (⟨b,by omega⟩,⟨q-1,by omega⟩)
  have ex : ∃ w : Seed s g × Int × Int,
      Far step b (J.input n cap m t i) w.1 w.2.1 w.2.2 := by
    refine ⟨(y,((r:Int)-i)%m,F.seam t r),far_found large rfl ?_⟩
    change Distant F t i b (q-1+1) r step
    rwa [Nat.sub_add_cancel pos]
  rw [locate,dite_eq_right (not_exists.mpr (near_no wide pre)),dite_eq_left ex]
  obtain ⟨r',v,e,h,k⟩ := far_true ex.choose_spec
  cases d.unique v
  refine ⟨_,_,congrArg some (Prod.ext rfl (Prod.ext rfl k)),?_,?_⟩
  · simp only [h];exact down (Int.emod_emod _ _) div
  simp only [route,path,e,far_at v.dep,Int.add_zero,Int.toNat_natCast]
  have := d.dep.size;omega

end
end GSH.Strip
