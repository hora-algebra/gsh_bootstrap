module

public import GSH.PortPaper.Vacant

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


namespace PortFront
open PortLift Dossier PortProbe Bulletin PortPack
variable {v₀ v₁ v₂ : V}

variable {Θ η : Nat}

structure FreshV (J : Dispatching F) (E : Ledger F) (W : Lens)
    (a : PortRef A M V D b Aux g.d) (l : Nat)
    (u : Incidence.Program A M V D b Aux g.d) (v₀ v₂ : V)
    (S : RegisterState A M V D b Aux g.d)
    (x y : Incidence.Program A M V D b Aux g.d) (i : Nat) : Prop
    extends PortIssue J E S (x++y) a a i where
  text : erase (S.script (x++y))=u
  balance : LocalBasis J S (x++y) a x.length i v₂
  amount : v₀=S.resume J E x y v₂
  west : ∃ (cut k : Nat) (y₀ q₀ r₀ : Int) (brief : Option Int) (m : D.W.Mark),
    Almanac.ExposedV W a cut y₀ q₀ r₀ brief ∧
    BeforeV F (S.script (x++y)) k a.output ∧
    F.RegularArrival (S.script (x++y)) k ∧
    D.W.hitY ((cut:Int)-k) m ∧
    PortSignal.Open E l (S.script (x++y)) S.first k S.start.past m.1 cut

theorem earnedV (wait : Waiting J E u y S x) (can : Canonical u)
    (alone : a.Alone L (u++y))
    (visit : BeforeV F (S.script (x++y)) (headAt u) a.output)
    (safe : ∀ m, ¬S.Hazard J E (x++y) Θ η (E.beat S.past (x++y) x.length) m)
    (ex : Almanac.ExposedV W a cut y₀ q₀ r₀ brief)
    (arr : F.RegularArrival (S.script (x++y)) (headAt u))
    (pay : F.vData J.S J.reg J.step (u++y) a.output=
      some (T.act v₂ (prod T (between (u++y) (headAt u) (a.haltAt s)))))
    (ask : ∃ m : D.W.Mark, D.W.hitY ((cut:Int)-headAt u) m ∧
      PortSignal.Open E l (S.script (x++y)) S.first (headAt u) S.start.past m.1 cut)
    (laws : Laws T) (amount : v₀=S.resume J E x y v₂) :
    FreshV J E W a l (u++y) v₀ v₂ S x y (S.portAt (x++y) a) := by
  obtain ⟨m,hit,guard⟩ := ask
  have charge := idleV wait (Or.inl ⟨alone,rfl⟩) visit safe
  refine ⟨charge,wait.script,?_,amount,_,_,_,_,_,_,_,ex,visit,arr,hit,guard⟩
  refine charge.based (wait.aligned can) (wait.head.symm ▸ Nat.le_of_lt visit.late) ?_
  have lo : headAt u ≤ a.haltAt s :=
    Nat.le_of_not_gt fun h =>
      empty_interval (F:=F) charge.opening.start.1 wait.arrived.valid
        (Nat.le_of_lt h) (Nat.le_of_lt visit.late) arr.1.alive.2
  have left : ¬a.data.val.kind.left := Bool.eq_false_iff.mp ex.angle.1
  rw [wait.head,wait.script,F.debit_known _ _ _ alone.1.1,Almanac.incoming,ite_eq_right left,pay]
  rw [between_prod laws _ lo (alone.1.1.halt F.space).2]
  exact T.action _ _ _


end PortFront
end
end GSH.Mixed.Cold

