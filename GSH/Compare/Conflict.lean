module

public import GSH.Compare.Patterns

@[expose] public section

/-! Each incompatibility follows by evaluating one fixed recipe. -/
set_option autoImplicit false
namespace GSH.Compare
noncomputable section
open Classical
variable {D E G T : Type} {d f : D} {e h : E} {g k : G} {i j : T}
variable {x y z : Vector D E G} {r : Recipe D E G}

namespace A
variable (a : A d z)
include a

theorem notF (b : F z) : False := by
  obtain ⟨e,x,y,h,u,v⟩ := a (.U none .gap) .left trivial
  obtain ⟨p,q,c,f,r⟩ := b (.U none .gap) .left trivial
  change x=far at h
  change y=0 at u
  change p=0 at c
  change q=0 at f
  rw [h,u,Int.add_zero] at v
  rw [c,f,Int.add_zero] at r
  exact incompatible v r (by decide)

theorem unique (b : A f z) : d=f := by
  apply Classical.byContradiction
  intro n
  obtain ⟨e,x,y,h,u,v⟩ := a (.U (some d) .gap) .left trivial
  obtain ⟨j,p,q,c,t,r⟩ := b (.U (some d) .gap) .left trivial
  rw [Low.ownL] at h
  rw [Low.otherL _ (Ne.symm n)] at c
  change x=far at h
  change y=0 at u
  change p=0 at c
  change q=0 at t
  rw [h,u,Int.add_zero] at v
  rw [c,t,Int.add_zero] at r
  exact incompatible v r (by decide)

theorem notR (b : R e z) : False := by
  obtain ⟨j,x,y,h,u,v⟩ := a .balance .left trivial
  obtain ⟨i,p,c,r⟩ := b .balance .left
  change y=0 at u
  rw [u,Int.add_zero] at v
  exact incompatible_signed h c v r (by decide)

theorem notCross (b : Cross g e z) : False := by
  obtain ⟨j,x,y,h,u,v⟩ := a .balance .left trivial
  obtain ⟨i,p,q,c,f,r⟩ := b .balance .left
  change y=0 at u
  change p=0 at c
  rw [u,Int.add_zero] at v
  rw [c,Int.zero_add] at r
  exact incompatible_signed h f v r (by decide)

theorem notZ (b : Z g z) : False := by
  obtain ⟨j,x,y,h,u,v⟩ := a (.U none .small) (.bias (some g)) trivial
  obtain ⟨p,c,r⟩ := b (.U none .small) (.bias (some g))
  rw [High.own] at c
  change x=one at h
  rw [h] at v
  exact incompatible_one u c v r (by decide)

theorem trueC (b : C f g z) : d=f := by
  apply Classical.byContradiction
  intro n
  obtain ⟨j,x,y,h,u,v⟩ := a (.U (some d) .small) (.bias (some g)) trivial
  obtain ⟨i,p,q,c,t,r⟩ := b (.U (some d) .small) (.bias (some g))
  rw [Low.ownL] at h
  rw [Low.otherL _ (Ne.symm n)] at c
  rw [High.own] at t
  change x=one at h
  change p=0 at c
  rw [h] at v
  rw [c,Int.zero_add] at r
  exact incompatible_one u t v r (by decide)

end A


namespace R
variable (a : R e z)
include a

theorem notF (b : F z) : False := by
  obtain ⟨j,x,h,v⟩ := a (.V none .gap) .left
  obtain ⟨p,q,c,f,r⟩ := b (.V none .gap) .left trivial
  change x=far at h
  change p=0 at c
  change q=0 at f
  rw [h] at v
  rw [c,f,Int.add_zero] at r
  exact incompatible v r (by decide)

theorem unique (b : R h z) : e=h := by
  apply Classical.byContradiction
  intro n
  obtain ⟨j,x,u,v⟩ := a (.V (some e) .gap) .left
  obtain ⟨i,p,c,r⟩ := b (.V (some e) .gap) .left
  rw [Low.ownR] at u
  rw [Low.otherR _ (Ne.symm n)] at c
  change x=far at u
  change p=0 at c
  rw [u] at v
  rw [c] at r
  exact incompatible v r (by decide)

theorem trueCross (b : Cross g h z) : e=h := by
  apply Classical.byContradiction
  intro n
  obtain ⟨j,x,u,v⟩ := a (.V (some e) .gap) .left
  obtain ⟨i,p,q,c,t,r⟩ := b (.V (some e) .gap) .left
  rw [Low.ownR] at u
  rw [Low.otherR _ (Ne.symm n)] at t
  change x=far at u
  change p=0 at c
  change q=0 at t
  rw [u] at v
  rw [c,t,Int.add_zero] at r
  exact incompatible v r (by decide)

theorem notZ (b : Z g z) : False := by
  obtain ⟨j,x,h,v⟩ := a (.V none .gap) .right
  obtain ⟨p,c,r⟩ := b (.V none .gap) .right
  change x=far at h
  change p=0 at c
  rw [h] at v
  rw [c] at r
  exact incompatible v r (by decide)

theorem notC (b : C d g z) : False := by
  obtain ⟨j,x,h,v⟩ := a .balance .right
  obtain ⟨i,p,q,c,t,r⟩ := b .balance .right
  change q=0 at t
  rw [t,Int.add_zero] at r
  exact incompatible_signed c h r v (by decide)
end R

namespace F
variable (a : F z)
include a

theorem notC (b : C d g z) : False := by
  obtain ⟨x,y,u,v,w⟩ := a (.U none .middle) (.bias (some g)) trivial
  obtain ⟨i,p,q,c,t,r⟩ := b (.U none .middle) (.bias (some g))
  rw [High.own] at t
  change p=two at c
  rw [c] at r
  exact incompatible_two u v t w r (by decide)

theorem notCross (b : Cross g e z) : False := by
  obtain ⟨x,y,u,v,w⟩ := a (.V none .gap) .left trivial
  obtain ⟨i,p,q,c,t,r⟩ := b (.V none .gap) .left
  change x=0 at u
  change y=0 at v
  change p=0 at c
  change q=far at t
  rw [u,v,Int.add_zero] at w
  rw [c,t,Int.zero_add] at r
  exact incompatible r w (by decide)
end F

namespace Z
variable (a : Z k z)
include a

theorem notC (b : C d g z) : False := by
  obtain ⟨x,h,v⟩ := a (.U none .gap) .right
  obtain ⟨i,p,q,c,t,r⟩ := b (.U none .gap) .right
  change x=0 at h
  change p=far at c
  change q=0 at t
  rw [h] at v
  rw [c,t,Int.add_zero] at r
  exact incompatible r v (by decide)

theorem notCross (b : Cross g e z) : False := by
  obtain ⟨x,h,v⟩ := a (.V none .small) (.bias none)
  obtain ⟨i,p,q,c,t,r⟩ := b (.V none .small) (.bias none)
  change q=one at t
  rw [t,Int.add_comm] at r
  exact incompatible_one c h r v (by decide)
end Z
end
end GSH.Compare

