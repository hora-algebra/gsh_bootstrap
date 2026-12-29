module

public import GSH.Beacon.Marker

@[expose] public section

/-! The bound on an earlier target is five exceptional spares and
one fixed list. The estimate is uniform in the period, the marker
spacing and the number of possible predictions. -/
set_option autoImplicit false
namespace GSH.Beacon
open Mix Mix.Residues Mix.Addresses Mix.Carry
open scoped Classical
noncomputable section
open Mixed.PacketSpec
variable {A : Type} {p : Param}
open Mix.Microscopic
variable {B n : Nat}
namespace Channel
variable (D : Channel A B n) {v : D.Raw} {d t r x y k : Int} {a b : A} {s : Fin n}
variable {δ h t : Int} {M : Int → Prop} {Z : D.Coarse k}

def Clears (M : Int → Prop) (Z : D.Coarse k) (δ h : Int) (c : Fin n → Int) :=
  ∃ b, ∀ s, δ≤3*(c s-h) → ¬evident M h (c s) k →
     ∃ i : D.Mark, D.coarse Z (b-c s) i ∧ i.2=s

theorem calibrated {c : Fin n → Int} {b : Int}
    (hit : ∀ s, ∃ i : D.Mark, D.coarse Z (b-c s) i ∧ i.2=s) :
    D.Clears M Z δ h c := ⟨b,fun s _ _ => hit s⟩

theorem previous {c : Fin n → Int}
    (hit : ∀ s, δ≤3*(c s-h) → ∃ y, M y ∧ h≤y ∧ y≤c s-k)
    (a : Next M h t) : D.Clears M Z δ h c := by
  refine ⟨0,fun s hd no => ?_⟩
  obtain ⟨y,m,x,e⟩ := hit s hd
  exact False.elim (no ⟨t,a,Int.le_trans (a.2.2 y m x) e⟩)

theorem earlier_bound {c : Fin n → Int} (sep : Separate k c) (hk : 0≤k)
    (a : Next M h t) (ok : D.Clears M Z δ h c)
    (labels : ∀ s, ∃ u, Next M (c s) u ∧ ∃ i : D.Mark, D.hitY (u-c s) i ∧ i.2=s) :
    D.limited (fun s v => h≤c s ∧ D.earlier M Z δ h (c s) v) 1 5 := by
  obtain ⟨b,hb⟩ := ok
  have small := ((strip sep t).or (D.displacements (t-h))).or (D.broad_cost Z (b-h) hk)
  refine ⟨_,D.direct_one (t-h),small.implies ?_⟩
  rintro s ⟨v,⟨he,u⟩,no⟩
  rcases u with ⟨y,z,_,yes⟩|⟨missing,step|⟨far,coarse⟩⟩
  · exact False.elim (no (by rw [first a z];exact yes))
  · have span : c s-k<t := Int.lt_of_not_ge (fun q => missing ⟨_,a,q⟩)
    by_cases mid : t<c s
    · exact Or.inl (Or.inl ⟨span,mid⟩)
    · obtain ⟨u,e,i,hit,eq⟩ := labels s
      have f := first e (next_of a he (by omega))
      subst u
      refine Or.inl (Or.inr ⟨i,c s-h,v,eq,?_,step,no⟩)
      rw [show t-h-(c s-h)=t-c s by omega]
      exact hit
  · obtain ⟨i,e,same⟩ := hb s far missing
    refine Or.inr ⟨i,c s-h,v,same,?_,coarse⟩
    rw [show b-h-(c s-h)=b-c s by omega]
    exact e

theorem next_exists {M : Int → Prop} {h t : Int} (m : M t) (p : h≤t) :
    ∃ u, Next M h u := by
  suffices ex : ∀ n : Nat, ∀ t : Int, M t → h≤t → t≤h+n → ∃ u, Next M h u by
    exact ex (t-h).toNat t m p (by omega)
  intro n
  induction n with
  | zero =>
    intro t y l r
    exact ⟨t,y,l,fun _ _ _ => by omega⟩
  | succ n ih =>
    intro t y l r
    by_cases earlier : ∃ j, M j ∧ h≤j ∧ j<t
    · obtain ⟨j,w,b,q⟩ := earlier
      exact ih j w b (by omega)
    · exact ⟨t,y,l,fun u v le => Int.le_of_not_gt (fun lt => earlier ⟨u,v,le,lt⟩)⟩

end Channel

end
end GSH.Beacon
