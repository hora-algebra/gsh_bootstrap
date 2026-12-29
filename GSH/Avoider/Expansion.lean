module

public import GSH.Avoider.Prefix

@[expose] public section

/-!
The virtual probes fill every default gap before the next reset.
No claim of survival of untested applications is made at a restart.
-/
set_option autoImplicit false
namespace GSH.Avoider.Chart.Valid
open scoped Classical
noncomputable section
variable {α M V : Type} {d : Scale} {C : Chart d M V}
  {T : Action α M V} {P Q S U B : Probe V} {a b n m q t : Nat} (ok : C.Valid)
include ok

theorem inside (site : C.site S.pos) (g : C.Genuine T S B n)
    (later : n≤m) (earlier : (C.walk T B m).pos<(C.leap T (C.walk T B n)).pos) :
    C.Track T S B m := by
  have orig := ok.base site g.start
  rcases C.alternatives T (C.walk T B n) with ⟨q,h,eq⟩|⟨_,eq⟩
  · rw [eq] at earlier
    change (C.walk T B m).pos<q at earlier
    refine ⟨g.start,?_⟩
    intro a lt t early hit
    rcases Nat.lt_trichotomy a n with next|rfl|after
    · exact g.openEnd _ next _ hit
    · have := C.only hit h
      omega
    exact ok.conflict T orig h after (Nat.lt_trans (ok.walk_strict T orig lt) earlier) hit.1
  rw [eq] at earlier
  have bound : m≤n := by
    apply Nat.le_of_not_gt
    intro lt
    exact Nat.not_lt_of_le (ok.walk_order T orig (show n+1≤m from lt)) earlier
  have eq := Nat.le_antisymm later bound
  exact eq ▸ g.track

theorem virtual_pass (site : C.site B.pos) (lo : C.cost (C.walk T B n).pos≤t) :
    ∃ m, n≤m ∧ t≤C.cost (C.walk T B m).pos ∧
      C.cost (C.walk T B m).pos≤t+(d.G+7*d.R) := by
  let test := fun m => n≤m ∧ t≤C.cost (C.walk T B m).pos
  have possible : test (n+t) := by
    refine ⟨by omega,?_⟩
    rw [C.walk_pos]
    have positive : 0<d.G-2*d.R := by have := d.source; unfold Scale.G; omega
    have := Nat.le_mul_of_pos_right (n+t) positive
    have := (ok.summed site (n+t)).1
    omega
  obtain ⟨m,⟨later,ready⟩,minimum⟩ := least_exists (P:=test) ⟨_,possible⟩
  refine ⟨m,later,ready,?_⟩
  rcases Nat.lt_or_eq_of_le later with lt|rfl
  · have before : C.cost (C.walk T B (m-1)).pos<t := by
      apply Nat.lt_of_not_le
      intro hits
      have := minimum (m-1) ⟨by omega,hits⟩
      omega
    have step := (ok.forward (ok.walk_site T site (m-1))).2.2.2
    change C.cost (C.walk T B (m-1+1)).pos≤_ at step
    rw [show m-1+1=m by omega] at step
    omega
  omega

theorem fill (site : C.site S.pos) (g : C.Genuine T S B n)
    (lo : C.cost (C.walk T B n).pos≤t)
    (hi : t≤C.cost (C.leap T (C.walk T B n)).pos) :
    ∃ U m, C.Track T S U m ∧ t≤C.cost (C.walk T U m).pos ∧
      C.cost (C.walk T U m).pos≤t+(d.G+7*d.R) := by
  obtain ⟨m,l,h,u⟩ := ok.virtual_pass (ok.base site g.start) lo
  rcases Nat.lt_or_ge (C.walk T B m).pos (C.leap T (C.walk T B n)).pos with before|after
  · exact ⟨B,m,ok.inside site g l before,h,u⟩
  obtain ⟨U,b,g',eq⟩ := g.leap
  have := C.monotone after
  exact ⟨U,b,g'.track,by rwa [eq],by rw [eq]; omega⟩

theorem fill_from (site : C.site S.pos) (path : C.Reach T P Q)
    (g : C.Genuine T S B n) (eq : C.walk T B n=P) (lo : C.cost P.pos≤t)
    (hi : t≤C.cost Q.pos) :
    ∃ U m, C.Track T S U m ∧ t≤C.cost (C.walk T U m).pos ∧
      C.cost (C.walk T U m).pos≤t+(d.G+7*d.R) := by
  induction path generalizing B n with
  | same => exact ⟨B,n,g.track,by rwa [eq],by rw [eq]; omega⟩
  | @more P Q tail ih =>
    rcases Nat.le_total t (C.cost (C.leap T P).pos) with before|after
    · exact ok.fill site g (by rwa [eq]) (by rwa [eq])
    obtain ⟨U,b,h,same⟩ := g.leap
    rw [eq] at same
    exact ih h same after hi

theorem fill_to (site : C.site S.pos) (path : C.Reach T S Q)
    (lo : C.cost S.pos≤t) (hi : t≤C.cost Q.pos) :
    ∃ U m, C.Track T S U m ∧ t≤C.cost (C.walk T U m).pos ∧
      C.cost (C.walk T U m).pos≤t+(d.G+7*d.R) :=
  ok.fill_from site path (C.beginTrack T S) rfl lo hi
end
end GSH.Avoider.Chart.Valid
