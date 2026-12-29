module

public import GSH.Mixed.Geom.Breaks

@[expose] public section

/-! Reading a primitive two-sided line from a finite suffix.
The right end is the origin, so this information is invariant
under translation of the observed suffix. -/
set_option autoImplicit false
namespace GSH.Mixed.Geom
open GSH.High GSH.Mix.Period
open scoped Classical
noncomputable section

variable {α : Type} {f f' : Nat → α} {h h' : Line α} {b b' p q n m i d : Nat}

theorem least_below (s : 0<p) (a : Periodic p h) : ∃ q : Nat, q ≤ p ∧ Least q h := by
  induction p using Nat.strongRecOn with
  | ind p ih =>
    by_cases earlier : ∃ q : Nat, q<p ∧ 0<q ∧ Periodic q h
    · obtain ⟨q,small,pos,per⟩ := earlier
      obtain ⟨k,cap,least⟩ := ih q small pos per
      exact ⟨k,by omega,least⟩
    · refine ⟨p,Nat.le_refl _,by omega,a,?_⟩
      intro t pos ok
      by_cases le : (p:Int) ≤ t
      · exact le
      exact (earlier ⟨t.toNat,by omega,by omega,by rw [Int.toNat_of_nonneg (by omega)]; exact ok⟩).elim

theorem per_mod (pos : 0<p) {l r : Nat}
    (run : GSH.Sites.Per f l r p) (small : l+i<r) :
    f (l+i%p)=f (l+i) := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases tiny : i<p
    · rw [Nat.mod_eq_of_lt tiny]
    · have eq := run (l+(i-p)) (by omega) (by omega)
      rw [show l+(i-p)+p=l+i by omega] at eq
      rw [Nat.mod_eq_sub_mod (by omega),ih _ (by omega) (by omega)]
      exact eq.symm

def extension (f : Nat → α) (l n p : Nat) : Line α :=
  fun i => f (l+((i+n)%p).toNat)

theorem extension_period (f : Nat → α) (l n p : Nat) :
    Periodic p (extension f l n p) := by
  intro i
  unfold extension
  rw [show i+p+n=i+n+p by omega,Int.add_emod_right]

structure View (d : Nat) (f : Nat → α) (b n q : Nat) (h : Line α) : Prop where
  small : q ≤ d
  primitive : Least q h
  agree : ∀ i, i<n → h ((i:Int)-n) = f (b-n+i)

namespace View

theorem of_period (width : n≤b) (pos : 0<p) (small : p≤d)
    (per : GSH.Sites.Per f (b-n) b p) :
    ∃ q h, View d f b n q h := by
  let h := extension f (b-n) n p
  obtain ⟨q,cap,least⟩ := least_below pos (show Periodic p h from extension_period _ _ _ _)
  refine ⟨q,h,Nat.le_trans cap small,least,?_⟩
  intro i hi
  unfold h extension
  rw [Int.sub_add_cancel,←Int.natCast_emod,Int.toNat_natCast]
  exact per_mod pos per (by omega)

theorem same (one : View d f b n p h) (two : View d f b n q h')
    (width : 2*d≤n) : h=h' := by
  have := one.small
  have := two.small
  apply fine_wilf (l:= -(n:Int)) (r:=0) one.primitive.1 two.primitive.1
    one.primitive.2.1 two.primitive.2.1 (by omega)
  intro z lo hi
  have eq := (one.agree (z+n).toNat (by omega)).trans (two.agree _ (by omega)).symm
  rwa [show ((z+n).toNat:Int)-n=z by omega] at eq

theorem unique (one : View d f b n p h) (two : View d f b n q h')
    (width : 2*d≤n) : p=q ∧ h=h' := by
  have e := one.same two width
  have := Least.unique (a:=one.primitive) (b:=two.primitive) e
  exact ⟨by omega,e⟩

theorem congr (one : View d f b n p h)
    (eq : ∀ i, i<n → f (b-n+i)=f' (b'-n+i)) : View d f' b' n p h :=
  ⟨one.small,one.primitive,fun i hi => (one.agree i hi).trans (eq i hi)⟩

end View
end
end GSH.Mixed.Geom
