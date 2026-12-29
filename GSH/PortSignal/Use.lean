module

public import GSH.PortSignal.Issue

@[expose] public section

set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Geom.Tape Avoider GSH.Recall GSH.Incidence GSH.Mixed.PacketSpec
open scoped Classical
noncomputable section
variable {A M V Aux : Type} {g : RawScale} {R : Raw A g}
    {C : Code A M} {s : GSH.Sites.Scale} {L n b : Nat}
    {p : Param} {U : GSH.Beacon.Tables p} {D : GSH.Beacon.Ports U n}
    {T : Action A M V}
    {F : Almanac T R s C L (Record D M V b Aux)}
    {J : Dispatching F} {E : Ledger F}
    {a c z : PortRef A M V D b Aux g.d}
    {t t' x y v u : Incidence.Program A M V D b Aux g.d}
    {w : Journal A M (Record D M V b Aux) g.d}
    {i j k l m r q : Nat}
    {d : Bid p M V} {o : Ticket p M V}

open Journal Hot

open GSH.Bidding
variable {S S₁ : RegisterState A M V D b Aux g.d}
    {A₀ A₁ : Solicits p} {δ δ' : Int}
    {h : Replacement p} {m₀ : Mandate p M V}
    {B : GSH.Orbit.Lamp A} {Z : D.E.Coarse B.k}
    {W : Lens} {y₀ q₀ r₀ : Int} {brief : Option Int}
    {cut : Nat} {t₀ : Int}


namespace PortSignal

open Beacon PortPack Mix.Residues
variable {x₀ x₁ : Int} {v₀ : D.W.Raw} {j₀ : D.W.Mark} {s₀ : Fin n}

namespace Open
variable (e : Open E l w r i h v₀ x₀)
include e

theorem shifted (same : x₀%D.plain=x₁%D.plain) : Open E l w r i h v₀ x₁ := by
  have move : EqAt U 0 x₀ x₁ := EqAt.zero.mpr (down same
    (Int.dvd_trans (Int.dvd_mul_right ..) (Int.dvd_mul_right ..)))
  have eq : x₀%D.W.X.order=x₁%D.W.X.order :=
    down same (Int.dvd_trans (Int.dvd_trans (Int.dvd_mul_right ..) (Int.dvd_mul_left ..))
      (Int.dvd_mul_right ..))
  have prior (j : Int) : v₀.sees (x₀-j) ↔ v₀.sees (x₁-j) := by
    unfold Beacon.View.sees
    rw [congr_sub eq rfl]
  have low (v : Beacon.Past p) :
      (trial (D:=D) v₀ x₀).L v ↔ (trial (D:=D) v₀ x₁).L v :=
    old rfl move
  have back (v : Back p) :
      (trial (D:=D) v₀ x₀).W v ↔ (trial (D:=D) v₀ x₁).W v := by
    apply weak _ move
    cases v
    · exact .single (EqAt.zero.mpr rfl)
    exact .right (EqAt.zero.mpr rfl) _ _
  exact ⟨e.ok,e.regular,fun _ yes => (low _).mp (e.kept _ yes),
    fun a k lt age => (and_congr (low _) (back _)).mp (e.low a k lt age),
    (prior _).mp e.here,fun _ p => (prior _).mp (e.live _ p),
    fun _ f p n => (low _).mp (e.settled _ f p n)⟩

theorem pre (y : BeforeV F w i a.output) :
    Earlier (trial (D:=D) v₀ x₀) E w h r a.output 0 where
  saved _ g := ⟨_,e.kept _ g,rfl⟩
  rows _ k _ lt age := by
    rw [y.equal] at age
    exact ⟨_,(e.low _ k (y.none _ k lt) (by unfold PortPack.budget;omega)).1,rfl⟩
  visits j early p₀ far := by
    rw [y.equal] at far
    obtain ⟨lt,att,cost⟩ := p₀
    rw [y.equal] at cost
    have before : j<i := by
      rcases Nat.lt_trichotomy j i with a|a|a
      · exact a
      · rw [a] at far;omega
      exact (y.gap j a lt att).elim
    exact ⟨_,e.settled _ early ⟨before,att,cost⟩ far,rfl⟩


theorem checks (y : BeforeV F w i a.output) :
    (trial (D:=D) v₀ x₀).Before F 0 l E.radius w a where
  covers z known lt age := by
    rw [y.equal] at age
    refine ⟨_,(e.low z known (y.none _ known lt) (by unfold PortPack.budget;omega)).2,?_⟩
    cases z.back
    · exact .single (EqAt.zero.mpr rfl)
    exact .right (EqAt.zero.mpr rfl) _ _
  visits j p₀ := by
    rw [Int.sub_zero]
    obtain ⟨lt,att,cost⟩ := p₀
    rw [y.equal] at cost
    rcases Nat.lt_trichotomy j i with low|low|low
    · exact e.live _ ⟨low,att,cost⟩
    · subst j; exact e.here
    exact (y.gap _ low lt att).elim

end Open

end PortSignal

end
end GSH.Mixed.Cold

