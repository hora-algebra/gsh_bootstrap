module

public import GSH.PortSignal.Use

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

theorem openNow (window : West A₀ E w h r i (budget p l E.radius) 0)
    (arrives : F.RegularArrival w i) (present : A₀.prior i)
    (v : A₀.left U x₀) (shows : ∀ x, A₀.prior x → v₀.sees (x₀-x)) :
    Open E l w r i h v₀ x₀ where
  ok := window.ok
  regular := arrives
  kept _ e := old_ok v (window.kept _ e)
  low z known lt age := by
    have := mono F w (Nat.le_of_lt lt)
    obtain ⟨a,b⟩ := window.low z known lt (low_cost window.ok known
      (by unfold neighbors;omega))
    exact ⟨old_ok v b,weak_ok v a⟩
  here := shows _ present
  live j p₀ := by
    have ans := shows _ (window.live j p₀.1 p₀.2.1
      (cost window.ok (before p₀ (by unfold PortPack.budget;omega))))
    rwa [Int.sub_zero] at ans
  settled j early p₀ far := old_ok v (window.settled j p₀.1 p₀.2.1
    (cost window.ok (before p₀ (by unfold PortPack.budget;omega))) early far)

theorem supplies (fin : F.Final) (causal : Causal E)
    (ok : Almanac.permitted L w) (donor : WellFormed L t)
    (pending : Cold.Pending w r) (same : Smooth R.letter (erase w) t k)
    (arrives : F.RegularArrival w k) (living : Alive (F.line t) k)
    (granted : (listAt E l t k h r).left U x₀)
    (shows : ∀ x, (listAt E l t k h r).prior x → v₀.sees (x₀-x)) :
    Open E l w r k h v₀ x₀ := by
  have e : Approach F w t r k k :=
    ⟨fin,ok,donor,pending,same,Nat.le_refl _,fun _ _ u => u,fun _ y _ => y⟩
  exact openNow ((e.upstream causal _).prepared h) arrives (listHere h r living) granted shows


end PortSignal

end
end GSH.Mixed.Cold

