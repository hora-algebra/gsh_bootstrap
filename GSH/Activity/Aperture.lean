module

public import GSH.Mixed.SlotGap
public import GSH.Service.Incoming
public import GSH.Mixed.Change
public import GSH.Orbit.Lantern

@[expose] public section

/-! The pilot at an opening can be tested on that declaration
alone. The analogous fact holds for a finish. This matters when
there is a long gap between the two halves of a pair. -/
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

namespace PortRef
variable (m : PortRef A M V D b Aux d)

def origin := if m.kind.left then m.left else m.saved.atV m.left
def dest := if m.kind.right then m.right else m.saved.atU m.right
def west : Option D.W.Raw :=
  if m.kind.left then some m.saved.left.pilot else none
def east : Option D.E.Raw :=
  if m.kind.right then some m.saved.right.pilot else none

def startBias (f : PortData A M V D b Aux d) : Int :=
  -(f.val.startTrim.val:Int) + if f.val.kind.left then 0 else span f.val.payload.x
def endBias (f : PortData A M V D b Aux d) : Int :=
  (f.val.endTrim.val:Int) - if f.val.kind.right then 0 else span f.val.payload.y

theorem left_bias : m.origin=(m.input:Int)+startBias m.data := by
  unfold origin left Record.atV startBias kind saved
  split <;> omega

theorem right_bias : m.dest=(m.output:Int)+endBias m.data := by
  unfold dest right Record.atU endBias kind saved
  split <;> omega

theorem Own.pilots {t : Incidence.Program A M V D b Aux g.d}
    (e : a.Own c L t) (pos : 0<L) :
    (a.item c).goal.opening=a.origin ∧ (a.item c).goal.finish=c.dest ∧
    (a.item c).onLeft=a.west ∧ (a.item c).onRight=c.east := by
  rw [e.blend pos]
  unfold PortRef.blend origin dest west east
  have u := e.start.1.long.2.2
  rcases e with ⟨_,rfl⟩|k
  ·
    cases r : a.kind <;> first | exact ⟨rfl,rfl,rfl,rfl⟩ | exact (u r).elim
  simp only [k.roles.1,k.roles.2.2.2,ite_true]
  exact ⟨rfl,rfl,rfl,rfl⟩

end PortRef
end
end GSH.Mixed.Cold
