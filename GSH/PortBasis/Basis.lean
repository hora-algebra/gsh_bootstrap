module

public import GSH.PortLift.Edges

@[expose] public section

/-! A local value installed on entry to an interrupted episode need not
be the image of a value at the episode origin. Account from the actual
entry position, retaining all earlier checks on the same journal. -/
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
namespace Dossier
variable {S S₁ : RegisterState A M V D b Aux g.d}

variable {v₀ v₁ v₂ : V}
  {X : RegisterState A M V D b Aux g.d}
  {m₀ : Mandate p M V}
  {base : Journal A M (Record D M V b Aux) g.d}



structure LocalBasis (J : Dispatching F) (S : RegisterState A M V D b Aux g.d)
    (t : Incidence.Program A M V D b Aux g.d) (a : PortRef A M V D b Aux g.d)
    (l i : Nat) (v₀ : V) : Prop where
  bound : l≤i
  amount : F.debit J.S J.reg J.step (erase (S.script t)) a.output=T.act v₀ (Ordered T t l i)

theorem relative (t : Incidence.Program A M V D b Aux g.d)
    (laws : Laws T) (lo : l≤i) (hi : i≤j) (v₀ : V) :
    T.act (T.act v₀ (Ordered T t l i)) (Ordered T t i j)=T.act v₀ (Ordered T t l j) := by
  rw [T.action,through t laws lo hi]

theorem on_tail (x y : Incidence.Program A M V D b Aux g.d) (j : Nat) :
    Ordered T (x++y) x.length j=prod T (y.take (j-x.length)) := by
  rw [Ordered,List.drop_take,List.drop_left]

namespace PortIssue
variable (e : PortIssue J E S t a c i)
include e

theorem based (l₀ : FirstGap t l) (lt : S.position t l≤a.output)
    (right : F.debit J.S J.reg J.step (erase (S.script t)) a.output=
      T.act v₀ (prod T (between (erase (S.script t)) (S.position t l) a.output))) :
    LocalBasis J S t a l i v₀ := by
  refine ⟨Nat.le_of_not_gt fun h => ?_,?_⟩
  · exact Nat.not_lt_of_ge lt (e.launch ▸ point_strict S.past l₀ h)
  rw [right,←e.launch,e.at_stage.before l₀ e.mark]

theorem debit (left : a.kind.left) (l₀ : FirstGap t l)
    (stop : S.position t l=a.haltAt s) :
    LocalBasis J S t a l i a.saved.left.claim := by
  refine e.based l₀ (stop ▸ (e.opening.start.1.halt F.space).2) ?_
  rw [F.effective _ _ _ e.opening.start.1 left,stop]

theorem offset (laws : Laws T) (bt : LocalBasis J S t a l i v₀)
    (stage : a.output≤S.position t k) (point : FirstGap t k) (early : k≤j) (y : V) :
    settleDebt J.K (F.debit J.S J.reg J.step (erase (S.script t)) a.output) y
      (prod T (between (erase (S.script t)) a.output (S.position t k)))
      (Ordered T t k j)=J.K.B.correct (T.act v₀ (Ordered T t l j)) y := by
  have step : i≤k :=
    Nat.le_of_not_gt fun bad =>
      Nat.not_lt_of_ge stage (e.launch ▸ point_strict S.past e.mark bad)
  rw [settleDebt,bt.amount,←e.launch,e.at_stage.before e.mark point]
  change J.K.B.correct (T.act _ (T.mul (Ordered T t i k) _)) _=_
  rw [through t laws step early,relative t laws bt.bound (Nat.le_trans step early)]

end PortIssue

end Dossier
end
end GSH.Mixed.Cold

