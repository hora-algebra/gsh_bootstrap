module

public import GSH.Mixed.Geom.GuardPast

@[expose] public section

/-! Recovery of the whole common ordered prefix through the
half guard, including coincident hard packets. -/
set_option autoImplicit false
namespace GSH.Mixed.Geom
open GSH.Avoider GSH.High GSH.Mix.Period
open scoped Classical
noncomputable section

variable {α M V D D' : Type} {L : Nat} {g : RawScale} {T : Action α M V}
  {R : Raw α g} {s : GSH.Sites.Scale} {C : Code α M}
  {A : Timeline T R s C L D} {K : Control R} {w : Word α}
  {t u v : Tape α M D g.d} {F : Run α} {p : Prior} {i j x z : Nat}

open Tape
variable {l m r : List (Run α)} {y : Run α → Prior → D}
  {U Z : Panel K w T t} {a b c n n₂ : Nat}
  {B Q X : Group α} {q : List (Group α)} {P : Pins K}
variable {U₀ Z₀ : Panel K w T A.text} {θ : Nat}
open GSH.Recall
variable {W : Cold.Almanac T R s C L D}
  {w' : Word α} {y' : Run α → Prior → D} {A' : Timeline T R s C L D}
  {k d e p₀ origin beginAt : Nat}


theorem SameValues.narrow (values : SameValues K w y y' a b) (lt : c≤b) :
    SameValues K w y y' a c := by
  intro F p yes seen
  exact values F p yes ⟨seen.1,Nat.le_trans seen.2 lt⟩

theorem SameValues.west (values : SameValues K w y y' 0 b) (lt : a+g.base≤b) :
    WestData K w a y y' := by
  intro F endAt p yes
  have := yes.inner
  have := K.look_size
  exact values F p yes ⟨.inl rfl,by omega⟩ (Nat.zero_le _)

theorem Bare.common (bare : Bare R w a (a+n) k) (cov : OffsetCovariant R)
    (part : Fragment R w w' 0 (a+n)) (values : SameValues K w y y' 0 (a+n))
    (beginAt : a≤c) (room : c+k*g.d+2*g.d≤d) (endAt : d+g.base≤a+n)
    (kept : K.coord w c+d=K.coord w d+c) (T : Action α M V) :
    SamePast (K.project w T y) (K.project w' T y') (K.coord w c) := by
  let l := K.closedRuns w d
  let z := max c (K.next w .first l).out
  have early : z≤a+n := by
    have := K.closed_cut w d
    unfold z l
    omega
  have closed : l=K.closedRuns w' d :=
    (part.smaller (Nat.le_refl _) (by omega)).closed K
  have known : ∀ F∈l, VisiblePanel K 0 (a+n) F := by
    intro F mem
    obtain ⟨yes,endAt⟩ := (K.closed_mem w d).mp mem
    have := g.positive
    have := K.wide
    have := yes.inner (by omega)
    have := K.look_size
    exact ⟨.inl rfl,by omega⟩
  have last : (K.next w .first l).out≤z := Nat.le_max_right ..
  obtain ⟨e₁,e₂⟩ :=
    part.same_interval values (K.closed_valid w d) (Nat.zero_le _) known last early T
  have next := (part.review (Nat.zero_le _) (Nat.le_refl (a+n))).guard cov bare
  obtain ⟨s,old⟩ := bare.retained part.left beginAt room (by omega) K T y
  obtain ⟨s',new⟩ := next.retained part.right beginAt room (by omega) K T y'
  refine ⟨K.interval w T y .first l z,s,s',old,?_,?_⟩
  · rw [e₂]
    unfold z
    unfold l at closed
    rw [e₁,closed]
    exact new
  have h := (K.closed_valid w d).interval_length T y last (Nat.le_trans early part.left)
  have drift := K.retained (w:=w) (d:=d)
  have enough : c≤z := Nat.le_max_left ..
  rw [show Prior.first.out=0 by rfl,Nat.zero_add] at h
  unfold l at *
  omega

end
end GSH.Mixed.Geom

