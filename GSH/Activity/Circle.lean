module

public import GSH.Activity.Pilots
public import GSH.Mixed.Geom.PanelLetters

@[expose] public section

/-! On a single left, the true and recorded positions can
differ by an arbitrary number of periods. The first forward
marker is either transported along the circle or stays fixed
in the common tail. -/
set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Geom.Tape Avoider Dispatch PacketSpec
open scoped Classical
noncomputable section
variable {A M V H Y E : Type} {T : Action A M V} {p : Param}
    {s : GSH.Sites.Scale} {g : RawScale} {R : Raw A g}
    {C : Code A M} {L : Nat}
    {K : Dispatch.Service T p} {P : Pinning.Config E K.n K.τ}
open Incidence
variable {U : Beacon.Tables p} {n b : Nat} {D : Beacon.Ports U n} {Aux : Type}
open GSH.Recall
variable {d : Nat} {w v : Journal A M (Record D M V b Aux) g.d} {i j h r q z : Nat}
    {a c : PortRef A M V D b Aux g.d}
open Mix.Microscopic Mix.Period High
namespace Compass
variable (B : GSH.Orbit.Lamp A) {f : High.Line A} {x t y q₀ u : Int}

theorem change_origin (early : x≤y) (room : y+q₀+B.k≤u)
    (vertical : Mix.Runs.Local x u q₀ f)
    (pos : 0<q₀) (same : q₀∣y-x) (found : Next (B.right f) x t) :
    (y≤t ∧ Next (B.right f) y t) ∨
    ∃ v, Next (B.right f) y v ∧ v-y=t-x ∧ v<y+q₀ := by
  by_cases before : y≤t
  · exact .inl ⟨before,Beacon.Channel.next_of found early before⟩
  obtain ⟨z,per,eq⟩ := Mix.Runs.extend pos vertical
  have copy (j : Int) (lo : x≤j) (hi : j+B.k≤u) : B.right f j ↔ B.right z j := by
    have a : Same j (j+B.k) f z := fun i l h => eq i (by omega) (by omega)
    exact ⟨B.future _ _ _ (fun _ l h => (a _ l h).symm),B.future _ _ _ a⟩
  have start := found.2.1
  have hit := (copy t start (by omega)).mp found.1
  have periodic := (B.periodic per).2
  have short : t<x+q₀ := by
    apply Int.lt_of_not_ge
    intro late
    have pred : B.right z (t-q₀) := by
      rw [←periodic (t-q₀),Int.sub_add_cancel];exact hit
    have := found.2.2 _ ((copy _ (by omega) (by omega)).mpr pred) (by omega)
    omega
  have shifted := periodic.more same
  have landing : B.right z (t+(y-x)) := by rw [shifted];exact hit
  refine .inr ⟨t+(y-x),⟨(copy _ (by omega) (by omega)).mpr landing,
    by omega,?_⟩,by omega,by omega⟩
  intro j hj low
  by_cases le : t+(y-x)≤j
  · exact le
  have seen := (copy j (by omega) (by omega)).mp hj
  have prev : B.right z (j-(y-x)) := by
    rw [←shifted (j-(y-x)),Int.sub_add_cancel]
    exact seen
  have := found.2.2 _ ((copy _ (by omega) (by omega)).mpr prev) (by omega)
  omega

theorem same_tag {Z : D.E.Coarse B.k} {δ : Nat} {l : D.E.Mark} {v : Int}
    (hr : D.E.Y.order∣y-x) (hc : Z.order∣y-x) (late : x≤y)
    (same : v=t ∨ v-y=t-x) (tag : Almanac.Tag (B:=B) (D:=D) Z δ x t l) :
    Almanac.Tag (B:=B) (D:=D) Z δ y v l := by
  have e {m : Int} (ok : m∣y-x) : (v-y)%m=(t-x)%m := by
    rcases same with rfl|g
    · apply Mix.Residues.congr_sub rfl
      exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd ok)
    rw [g]
  refine ⟨(Almanac.adjust (e hr)).mpr tag.1,fun k =>
    (Almanac.adjust (e hc)).mpr (tag.2 (by omega))⟩

end Compass
end
end GSH.Mixed.Cold
