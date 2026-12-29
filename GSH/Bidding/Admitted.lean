module

public import GSH.Bidding.Single

@[expose] public section

/-! The two unilateral sets of comparisons are sufficient for
the qualification consulted by the actual controller. -/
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
namespace Solicits
variable {S : Solicits p} {m : Nat}
variable {W : Lens} {y₀ q₀ r₀ : Int} {brief : Option Int}
    (cut : Nat) {t : Int}
variable {S' : Solicits p} {δ' : Int}

structure Eligible (F : Almanac T R s C L (Record D M V b Aux))
    (m : Nat) (w : Journal A M (Record D M V b Aux) g.d)
    (a c : PortRef A M V D b Aux g.d) : Prop where
  owned : a.Own c L (Journal.erase w)
  valid : Almanac.permitted L w
  reserve : block (F.changed w) c.output+2*m≤block (F.changed w) (headAt w)

namespace Eligible
variable (e : Eligible F m w a c)
include e

theorem pass (opened : F.OpenOK h w a) (closed : F.EndOK (B:=B) Z h w c)
    (past : F.Previous m w a c) (later : F.Following m w a c) :
    (F.pilots (B:=B) Z h).Qualified m w a.output :=
  ((F.pilots (B:=B) Z h).actual m e.valid e.owned).mpr
    ⟨(F.reports (B:=B) Z h e.owned).mpr ⟨opened,closed⟩,past,later,e.reserve⟩

theorem paired (Z : D.E.Coarse B.k)
    (left : a.kind.left) (right : c.kind.right)
    (pre : S.Before F δ h m w a) (post : S'.After F δ' h m w c)
    (l : S.Wants (a.left-δ) a.saved.left)
    (t : S'.Gives (c.right-δ') c.saved.right) :
    (F.pilots (B:=B) Z h).Qualified m w a.output :=
  e.pass (pre.supplies e.valid left l) (post.supplies e.valid right t)
    (pre.weak e.owned left l) (post.weak e.owned right t)

end Eligible

theorem from_high (e : Eligible F m w a a)
    (ex : Almanac.ExposedV W a cut y₀ q₀ r₀ brief) (wide : Almanac.Lit W F B Z)
    (pre : S.Before F δ h m w a) (post : S'.After F δ' h m w a)
    (prior : F.Prev w a.output i) (west : S.left U (cut-δ))
    (l : D.W.Mark) (code : D.W.hitY ((cut-δ)-(i-δ)) l)
    (provided : ∀ x, S.prior x → l.1.sees (cut-δ-x))
    (t : S'.Gives (a.right-δ') a.saved.right) :
    (F.pilots (B:=B) Z h).Qualified m w a.output := by
  rw [show cut-δ-(i-δ)=(cut-i:Int) by omega] at code
  have earlier : F.UsesWest h cut l.1 w a.output := by
    intro j p
    have g := provided _ (pre.visits _ p)
    rwa [show cut-δ-(j-δ)=(cut-j:Int) by omega] at g
  exact e.pass (ex.start_pilot wide e.valid prior code earlier)
    (post.supplies e.valid ex.angle.2 t)
    (OnLeft.passes _ e.owned ex wide.toSufficient west pre)
    (post.weak e.owned ex.angle.2 t)

theorem to_high (e : Eligible F m w a a)
    (ex : Almanac.ExposedU W a cut y₀ q₀ r₀ brief) (wide : Almanac.Lit W F B Z)
    (pre : S.Before F δ h m w a) (post : S'.After F δ' h m w a)
    (l : S.Wants (a.left-δ) a.saved.left) (east : S'.right U (cut-δ'))
    (period : q₀=(a.data.val.q.val:Int)) (small : B.Q≤s.g)
    (pending : Pending w r) (r0 : r≤a.output) (enough : 1≤m)
    (nx : Mix.Microscopic.Next (Compass.ray B R.letter (Journal.erase w)) cut t)
    (clear : Unmarked (Tape.observed T R (Journal.erase w)) (cut+20*s.R) (t+B.k).toNat)
    (o : D.E.Mark) (addr : Almanac.Tag (B:=B) (D:=D) Z s.δ cut t o)
    (provided : ∀ x, S'.later x → o.1.sees (x-(cut-δ'))) :
    (F.pilots (B:=B) Z h).Qualified m w a.output := by
  have pos : cut≤a.output+3*g.d := by
    have m := ex.known.within ex.positive ex.short wide.wide
    have := span.bounded (some (W.display b q₀ brief r₀))
    have eq := ex.actual
    unfold PortRef.right at eq
    omega
  obtain ⟨j,v,m⟩ := Almanac.exposed (F:=F) (m:=a) e.valid small pos pending r0
    (j:=headAt w) (by have := e.reserve;omega) nx clear
  have later : F.UsesEast h cut o.1 w a.output := by
    intro z p
    have g := provided _ (post.anchors _ p)
    rwa [show z-δ'-(cut-δ')=(z-cut:Int) by omega] at g
  exact e.pass (pre.supplies e.valid ex.angle.1 l)
    (ex.end_pilot wide e.owned.start.1 period nx addr v m e.valid later)
    (pre.weak e.owned ex.angle.1 l)
    (OnRight.passes _ e.owned ex wide.toSufficient east post)

end Solicits
end
end GSH.Bidding
