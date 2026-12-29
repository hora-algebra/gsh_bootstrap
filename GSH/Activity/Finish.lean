module

public import GSH.Activity.East
public import GSH.Activity.OpenList

@[expose] public section

/-! Link the two physical tests to the effective coordinates
of the mathematical target. -/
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
open Mix.Microscopic
variable {B : GSH.Orbit.Lamp A} (Z : D.E.Coarse B.k)

def EndList (h : Nat) (k : Int) (u : Option D.E.Raw) (valid : Prop)
    (w : Journal A M (Record D M V b Aux) g.d) (i : Nat) :=
  permitted L w ∧ match u with
  | some y => F.UsesEast h (i+k:Int) y w i
  | none => valid ∧ ∃ l, F.LabelEast (B:=B) Z k l w i ∧ F.UsesEast h (i+k:Int) l.1 w i

def EndOK (h : Nat) (w : Journal A M (Record D M V b Aux) g.d)
    (c : PortRef A M V D b Aux g.d) :=
  F.EndList (B:=B) Z h (PortRef.endBias c.data) c.east c.saved.y.isSome w c.output

theorem read_end (h : Nat) (k : Int) (u : Option D.E.Raw) (valid : Prop) :
    Marked (F.EndList (B:=B) Z h k u valid) := by
  cases u with
  | some y => exact F.read_east h k y
  | none =>
    have pr : Marked (fun w i => ∃ l, (permitted L w ∧ F.LabelEast (B:=B) Z k l w i) ∧
        (permitted L w ∧ F.UsesEast h (i+k:Int) l.1 w i)) :=
      Marked.exists_of D.E.marks (fun l =>
        (F.read_micro (B:=B) Z k l).two (F.read_east h k l.1) And)
    apply (pr.map (fun e => valid ∧ e)).iff
    intro w i _
    constructor
    · rintro ⟨v,l,⟨p,k⟩,_,y⟩;exact ⟨p,v,l,k,y⟩
    rintro ⟨p,v,l,k,y⟩;exact ⟨v,l,⟨p,k⟩,p,y⟩

theorem end_marked (h : Nat) : Marked (AtPort L (F.EndOK (B:=B) Z h)) := by
  let test := fun (f : PortData A M V D b Aux g.d) (_ : Int) =>
    F.EndList (B:=B) Z h (PortRef.endBias f)
      (PortRef.east ⟨f,0,0⟩) f.val.payload.y.isSome
  exact F.at_marked (show (0:Int)<1 by decide) test
    (fun _ _ => F.read_end (B:=B) Z _ _ _ _) (fun _ _ => Iff.rfl)

theorem finish_ready (k : a.Own c L (Journal.erase w)) (u : F.EndOK (B:=B) Z h w c)
    (near : F.Ambient h w c.output i) {y : Int}
    (gap : c.east=none → (s.δ:Int)≤3*(y-c.dest)) :
    D.finishReady i y s.δ (Compass.ray B R.letter (Journal.erase w)) Z (a.item c) := by
  unfold Beacon.Ports.finishReady
  have pos := k.pilots F.outset
  rw [pos.2.1,pos.2.2.2]
  have v := u.2
  cases eq : c.east with
  | some t =>
    rw [eq] at v
    dsimp only
    rw [c.right_bias]
    exact v _ near
  | none =>
    rw [eq] at v
    obtain ⟨_,l,⟨j,_,x,shift,_,m,ray,_,hit,co⟩,uses⟩ := v
    refine ⟨gap eq,m,l,?_⟩
    rw [c.right_bias,←shift]
    rw [←shift] at uses
    exact ⟨ray,hit,co,uses _ near⟩

end Almanac
end
end GSH.Mixed.Cold
