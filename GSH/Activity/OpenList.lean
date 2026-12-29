module

public import GSH.Activity.West

@[expose] public section

/-! The opening check is independent of the choice of lift
for the input residue. -/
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
namespace Almanac
variable (F : Almanac T R s C L (Record D M V b Aux))
open Mix.Residues

def OpenOK (h : Nat) (w : Journal A M (Record D M V b Aux) g.d)
    (a : PortRef A M V D b Aux g.d) :=
  F.OpenList h a.origin a.west a.saved.x.isSome w a.output

theorem west_congr {x y : Int} (u : Option D.W.Raw) (valid : Prop)
    (e : x%D.W.order=y%D.W.order) :
    F.OpenList h x u valid w i ↔ F.OpenList h y u valid w i := by
  have pred (t : D.W.Raw) : F.UsesWest h x t w i ↔ F.UsesWest h y t w i := by
    unfold UsesWest Beacon.View.sees
    apply forall_congr'
    intro j
    rw [congr_sub (down e (Int.dvd_mul_right ..)) (u:=(j:Int)) rfl]
  have code (l : D.W.Mark) : F.LabelWest x l w i ↔ F.LabelWest y l w i := by
    unfold LabelWest Beacon.Channel.hitY
    apply exists_congr
    intro j
    exact and_congr Iff.rfl (adjust (congr_sub (down e (Int.dvd_mul_left ..)) rfl))
  unfold OpenList
  cases u with
  | some t => exact and_congr Iff.rfl (pred t)
  | none => exact and_congr Iff.rfl (and_congr Iff.rfl
      (exists_congr fun l => and_congr (code l) (pred l.1)))

theorem open_marked (h : Nat) : Marked (AtPort L (F.OpenOK h)) := by
  let test := fun (f : PortData A M V D b Aux g.d) (x : Int) =>
    F.OpenList h (x+PortRef.startBias f)
      (PortRef.west ⟨f,0,0⟩) f.val.payload.x.isSome
  apply F.at_marked D.W.pos test (fun _ _ => F.read_open _ _ _ _)
  intro w a
  unfold OpenOK
  rw [a.left_bias]
  exact F.west_congr a.west a.saved.x.isSome (congr_add (Int.emod_emod _ _).symm rfl)

theorem start_ready (k : a.Own c L (Journal.erase w)) (u : F.OpenOK h w a)
    (near : F.Prior h w a.output i)
    {visible : Int → Prop}
    (see : ∀ j, F.Prev w a.output j → j=i ∨ visible j) :
    D.openReady i visible (a.item c) := by
  unfold Beacon.Ports.openReady
  have pos := k.pilots F.outset
  rw [pos.1,pos.2.2.1]
  have v := u.2
  cases eq : a.west with
  | some t =>
    rw [eq] at v
    exact v _ near
  | none =>
    rw [eq] at v
    obtain ⟨_,l,⟨j,pred,address⟩,uses⟩ := v
    exact ⟨j,l,(see j pred).imp_left (fun e => by omega),address,uses _ near⟩

end Almanac
end
end GSH.Mixed.Cold
