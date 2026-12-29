module

public import GSH.GuardScale.Opened

@[expose] public section

/-!
An inner address indexes the actual module tag. Its fine
entry is necessarily absent, so any earlier collision of an
inner identity with an unshifted-extra address forces genuine
angular equality. Outer names use the disjoint copy.
-/
set_option autoImplicit false
namespace GSH.GuardScale
noncomputable section
open Classical GuardBook Pack Pinning
variable {A P R E L : Type} {w : Schema A P R} {n k : Nat} {τ : Int}
    {G : Config E n τ} {B : Assembly G L k}

namespace Binding
variable (H : Binding G w) (B : Assembly G L k)
    {x y z α β a b : Int} {t : B.T}
variable {u v : B.W.P.Arm} {l r l' r' : Field B A P R}
variable {q q' : B.F.Tag}


theorem passiveL (v : B.F.L q x)
    (late : B.isLate q.1) : q.2=none := by
  obtain ⟨u,rfl,_,h⟩ := v
  change u.e=none
  obtain ⟨a,b,e⟩ := B.passive (x:=u) h.2.1 late
  have r := h.1.1.2.1
  rw [B.target,e] at r
  have w := r.2.1
  cases c : u.e with
  | none => rfl
  | some i => rw [c] at w;exact False.elim w

theorem address (u : B.typeOf t=.inner) :
    (H.key B t).index=some (.inl (B.front t ((B.is_inner t).mpr u))) := by
  rw [key,dite_eq_left ((B.is_inner t).mpr u)]
  rfl

theorem external (u : B.typeOf t=.outer) :
    (H.key B t).index=some (.inr (H.cmd B t).index) := by
  have n : t.1≠Scaled.inner n := fun h => by cases (u.symm.trans ((B.is_inner t).mp h))
  rw [key,dite_eq_right n,u]
  rfl

theorem joined (u : B.typeOf t=.positive) :
    (H.key B t).index=none ∧ (H.key B t).knob=none ∧
      (H.key B t).lamp=(H.cmd B t).lamp := by
  have n : t.1≠Scaled.inner n := fun h => by cases (u.symm.trans ((B.is_inner t).mp h))
  rw [key,dite_eq_right n,u]
  exact ⟨rfl,rfl,rfl⟩

theorem ordinary {f} (u : B.typeOf t=.ordinary f) :
    (H.key B t).index=none ∧ (H.key B t).lamp=none := by
  have n : t.1≠Scaled.inner n := fun h => by cases (u.symm.trans ((B.is_inner t).mp h))
  rw [key,dite_eq_right n,u]
  exact ⟨rfl,rfl⟩

theorem front_injective {t' : B.T} (h : t.1=Scaled.inner n)
    (e : t'.1=Scaled.inner n) (same : B.front t h=B.front t' e) : t=t' := by
  obtain ⟨i,x⟩ := t
  obtain ⟨j,y⟩ := t'
  change i=Scaled.inner n at h
  change j=Scaled.inner n at e
  subst i j
  change x=y at same
  subst y
  rfl

theorem same_inner (d : (B.F.info q).1=.inner)
    (e : (B.F.info q').1=.inner ∨ (B.F.info q').1=.outer)
    (l : B.F.L q x) (r : B.F.R q' y)
    (z : (H.key B q.1).index=(H.key B q'.1).index) :
    q=q' := by
  have link : q.1=q'.1 := by
    rw [H.address B d] at z
    rcases e with a|a
    · rw [H.address B a] at z
      exact front_injective B ((B.is_inner _).mpr d) ((B.is_inner _).mpr a) (Sum.inl.inj (Option.some.inj z))
    · rw [H.external B a] at z
      cases Option.some.inj z
  have p : B.isLate q.1 := by
    intro j eq
    change B.typeOf q.1=.inner at d
    cases d.symm.trans eq
  have f := passiveL B l p
  have w : ∃ z, B.F.L q' z := by
    obtain ⟨u,rfl,_,_,v,k,h⟩ := r
    exact ⟨_,v,Scaled.same.mpr h,rfl,k⟩
  obtain ⟨z,u⟩ := w
  have g := passiveL B u (link ▸ p)
  exact Prod.ext link (f.trans g.symm)

variable {H B}

theorem East.unique (f : B.F.R q y) (v : H.East B q y r) (t : H.East B q y r') :
    r=r' := by
  obtain ⟨u,rfl,rfl,_,v',d,h⟩ := f
  obtain ⟨z,w⟩ := H.west_exists B (q:=Scaled.tag u)
    (x:=B.W.P.physical v') ⟨v',Scaled.same.mpr h,rfl,d⟩
  have e := (together w v).trans (together w t).symm
  exact funext fun i => Int.add_left_cancel (congrFun e i)

end Binding
end
end GSH.GuardScale

