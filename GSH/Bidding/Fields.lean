module

public import GSH.Activity.Horizon

@[expose] public section

/-! The demands on each low incidence concern only one
aligned position and the colors, masks and raw predictions.
We can choose them before knowing the numerical or terminal
effect of the packet. -/
set_option autoImplicit false
namespace GSH.Bidding
open Mixed Mixed.Cold Mixed.Geom Geom.Tape Mixed.PacketSpec Incidence Beacon
open Avoider Recall Mix.Residues
open scoped Classical
noncomputable section
variable {A M V H Y E Aux : Type} {T : Action A M V} {p : Param}
    {s : GSH.Sites.Scale} {g : RawScale} {R : Raw A g} {C : Code A M}
    {U : Tables p} {n b d L : Nat} {D : Ports U n}
    {w v : Journal A M (Record D M V b Aux) g.d} {i j h r q z k : Nat}
    {a c : PortRef A M V D b Aux g.d}
    {F : Almanac T R s C L (Record D M V b Aux)}
    {B : GSH.Orbit.Lamp A} {Z : D.E.Coarse B.k}
    {δ x y u v₀ x' y' : Int}

structure Solicits (p : Param) extends Range p where
  prior : Int → Prop
  later : Int → Prop

namespace Solicits
variable (S : Solicits p)

structure Limited : Prop extends S.toRange.Limited where
  past : Mix.Small S.prior p.B
  future : Mix.Small S.later p.B

structure Wants (x : Int) (o : Opening D V) : Prop where
  ordinary : ∀ i, S.L i → ¬Beacon.Signed U i (Future.place (.lowU o.u) x)
  weak : ∀ e, S.W e → (∀ d, U.past (.first x o.weak d) e) ∧
      (∀ b v Z, U.past (.pair x b o.weak v Z) e)
  sees : ∀ z, S.prior z → o.pilot.sees (x-z)

structure Gives (x : Int) (o : Closing D M V) : Prop where
  ordinary : ∀ j, S.R j → Beacon.Signed U (Past.atEnd (.lowV o.packet.Z o.packet.v) x) j
  weak : ∀ e, S.Z e → (∀ d, U.tests (.last x o.weak o.mask d) e) ∧
      (∀ a u, U.tests (.pair a x u o.weak o.mask) e)
  sees : ∀ z, S.later z → o.pilot.sees (z-x)

theorem input (D : Ports U n) (small : S.Limited) (x : Int) (claim : V) :
    ∃ o : Opening D V, o.claim=claim ∧ S.Wants x o := by
  obtain ⟨a,w,b,g⟩ := S.toRange.directLeft U small.toLimited x
  exact ⟨⟨a,w,View.take D.W.X.big small.past (fun z => x-z),claim⟩,
    rfl,b,g,fun z h => View.taken D.W.X.big small.past (fun z => x-z) h rfl⟩

theorem output (D : Ports U n) (small : S.Limited) (x : Int) (price : V) (plan : LowPlan p M V) :
    ∃ o : Closing D M V, o.packet.y=price ∧ o.packet.plan=plan ∧ S.Gives x o := by
  obtain ⟨z,a,b,c,e,f⟩ := S.toRange.directRight U small.toLimited x
  exact ⟨⟨⟨z,a,price,plan⟩,b,c,View.take D.E.X.big small.future (fun z => z-x),price⟩,
    rfl,rfl,e,f,fun z h => View.taken D.E.X.big small.future (fun z => z-x) h rfl⟩

end Solicits
end
end GSH.Bidding
