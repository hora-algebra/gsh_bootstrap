module

public import GSH.Service.Board

@[expose] public section

/-!
The first threshold of the instruction, including the
clearance bit. Its start is either the scalar or the point
specified by a directed branch.
-/
set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Geom.Tape Avoider Dispatch PacketSpec
open scoped Classical
noncomputable section
variable {A M V H Y E : Type} {T : Action A M V} {p : Param}
    {s : GSH.Sites.Scale} {g : RawScale} {R : Raw A g}
    {C : Code A M} {L : Nat}
    {K : Dispatch.Service T p} {P : Pinning.Config E K.n K.τ}
variable (F : Almanac T R s C L Y) (S : Station K P)
namespace Almanac
variable (B : Board K H Y g.d)
    {t t' : Tape A M Y g.d} {i j a : Nat}

def whereAt (t : Tape A M Y g.d) (i : Nat) : Nat :=
  match (F.highData S B t i).bind Steady.start with
  | none => (F.chart t).scalar i
  | some h => B.path t i h

def clearance (t : Tape A M Y g.d) (i : Nat) :=
  match F.highData S B t i with
  | some v => v.command.2
  | none => false

def extra (s : GSH.Sites.Scale) (b : Bool) :=
  s.δ+400*s.R+(if b then s.g/2 else 0)

def requestAt (t : Tape A M Y g.d) (i : Nat) :=
  F.whereAt S B t i+extra s (F.clearance S B t i)

theorem start_forward (t : Tape A M Y g.d) (i : Nat) : i≤F.whereAt S B t i := by
  unfold whereAt
  split
  · exact (F.P.range _ _ i).1
  exact B.forward _ _ _

theorem threshold_forward (t : Tape A M Y g.d) (i : Nat) : i≤F.requestAt S B t i :=
  Nat.le_trans (F.start_forward S B t i) (Nat.le_add_right _ _)

theorem where_le : Arc (fun t i j => F.whereAt S B t i≤j) := by
  apply ((F.high_marked S B).left.two (F.scalar_le.two B.bound Prod.mk)
    (fun u r => match u.bind Steady.start with
      | none => r.1
      | some h => r.2 h)).iff
  intro t i j _ _
  unfold whereAt
  cases (F.highData S B t i).bind Steady.start <;> rfl

theorem offset_le (k : Nat) : Arc (fun t i j => F.whereAt S B t i+k≤j) := by
  apply ((F.where_le S B).between (Arc.limit k)).iff
  intro t i j _ _
  constructor
  · rintro ⟨_,_,_,a,b⟩;omega
  · intro h;exact ⟨_,F.start_forward S B t i,by omega,Nat.le_refl _,h⟩

theorem threshold_le : Arc (fun t i j => F.requestAt S B t i≤j) := by
  have e : Marked (F.clearance S B) :=
    (F.high_marked S B).map (fun r => match r with | some v => v.command.2 | none => false)
  apply (e.left.two ((F.offset_le S B (extra s true)).two
    (F.offset_le S B (extra s false)) Prod.mk) (fun u pair => if u then pair.1 else pair.2)).iff
  intro t i j _ _
  rw [requestAt]
  cases F.clearance S B t i <;> simp

def firstAt (t : Tape A M Y g.d) (i : Nat) :=
  (F.line t).pick (F.requestAt S B t i)

theorem arc_first :
    Arc (fun t i j => Tape.WellFormed L t ∧ j<(F.line t).bound ∧ F.firstAt S B t i=j) :=
  F.cold.pick (F.threshold_forward S B)
    ((Arc.literal F.cold.regular).two (F.threshold_le S B) And)

end Almanac
end
end GSH.Mixed.Cold
