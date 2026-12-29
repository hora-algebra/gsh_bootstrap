module

public import GSH.PortProbe.Standing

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


namespace PortProbe
open GSH.Beacon
variable {ω : Incidence.Opening D V}
open PortPack
variable {x₀ : Int}

theorem standing (window : West A₀ E w h r i (budget p l E.radius) 0)
    (v : A₀.Wants x₀ ω) : Standing E l w r i h ω x₀ where
  ok := window.ok
  kept _ e := old_ok v (window.kept _ e)
  low z known lt age := by
    have := mono F w (Nat.le_of_lt lt)
    obtain ⟨a,b⟩ := window.low z known lt (low_cost window.ok known
      (by unfold neighbors;omega))
    exact ⟨old_ok v b,weak_ok v a⟩
  live j p₀ := by
    have ans := v.sees _ (window.live j p₀.1 p₀.2.1
      (cost window.ok (before p₀ (by unfold PortPack.budget;omega))))
    rwa [Int.sub_zero] at ans
  settled j early p₀ far := old_ok v (window.settled j p₀.1 p₀.2.1
    (cost window.ok (before p₀ (by unfold PortPack.budget;omega))) early far)

theorem prompt (fin : F.Final) (causal : Causal E)
    (ok : Almanac.permitted L w) (donor : WellFormed L t)
    (pending : Cold.Pending w r) (same : Smooth R.letter (erase w) t k)
    (v : (array E t (budget p l E.radius) k h r 0).Wants (k-100*(s.δ:Int)) ω) :
    Permit E l w r k h ω := by
  have e : Approach F w t r k k :=
    ⟨fin,ok,donor,pending,same,Nat.le_refl _,fun _ _ u => u,fun _ y _ => y⟩
  exact standing ((e.upstream causal _).use h 0) v

namespace Standing
variable (e : Standing E l w r a.output h ω x₀)
include e

theorem pre : Earlier (trial ω x₀) E w h r a.output 0 where
  saved _ g := ⟨_,e.kept _ g,rfl⟩
  rows _ k _ lt age := ⟨_,(e.low _ k lt (by unfold PortPack.budget;omega)).1,rfl⟩
  visits _ early p₀ far := ⟨_,e.settled _ early p₀ far,rfl⟩

theorem checks : (trial ω x₀).Before F 0 l E.radius w a where
  covers z known lt age := by
    refine ⟨_,(e.low _ known lt (by unfold PortPack.budget;omega)).2,?_⟩
    cases z.back
    · exact .single (EqAt.zero.mpr rfl)
    exact .right (EqAt.zero.mpr rfl) _ _
  visits j p₀ := by rw [Int.sub_zero]; exact e.live _ p₀

end Standing

end PortProbe
end
end GSH.Mixed.Cold

