module

public import GSH.Mixed.Geom.EastMarker

@[expose] public section

/-! The pilot query uses relative coordinates only. Translation
preserves both the compressed response table and the detector. -/
set_option autoImplicit false
namespace GSH.Beacon
open Mixed.PacketSpec Mix.Microscopic
open scoped Classical
noncomputable section
variable {p : Param} {U : Tables p} {n : Nat} {D : Ports U n}

namespace Tables
variable (U : Tables p) (a q : Int)

theorem name_shift (i : Target p) : U.name (a+q) (i.shift q)=U.name a i := by
  have law (x : Int) : x+q-(a+q)=x-a := by omega
  cases i <;> simp [name,Target.shift,law]

theorem east_shift {Z Z' : Ahead p → Prop}
    (same : ∀ f, Z f ↔ Z' (f.shift q)) : U.east (a+q) Z'=U.east a Z := by
  funext k
  apply propext
  constructor
  · intro u i h f e
    exact (U.tests_shift i f q).mp
      (u _ ((U.name_shift a q i).trans h) _ ((same _).mp e))
  intro u i h f e
  have norm := U.name_shift (a+q) (-q) i
  rw [Int.add_neg_cancel_right] at norm
  have pair := same (f.shift (-q))
  rw [Ahead.shift_add,show -q+q=0 by omega,Ahead.shift_zero] at pair
  exact (U.tests_shift i f (-q)).mp (u _ (norm.trans h) _ (pair.mpr e))

theorem west_shift {Z Z' : Back p → Prop}
    (same : ∀ f, Z f ↔ Z' (f.shift q)) : U.west (a+q) Z'=U.west a Z := by
  funext k
  apply propext
  constructor
  · intro u i h f e
    exact (U.past_shift i f q).mp
      (u _ ((U.name_shift a q i).trans h) _ ((same _).mp e))
  intro u i h f e
  have norm := U.name_shift (a+q) (-q) i
  rw [Int.add_neg_cancel_right] at norm
  have pair := same (f.shift (-q))
  rw [Back.shift_add,show -q+q=0 by omega,Back.shift_zero] at pair
  exact (U.past_shift i f (-q)).mp (u _ (norm.trans h) _ (pair.mpr e))

end Tables

variable {x y q : Int} {vis vis' : Int → Prop} {L L' : Prop}

theorem Channel.later_shift {A : Type} {B : Nat} (D : Channel A B n)
    (same : ∀ r, vis r ↔ vis' (r+q)) (v : D.Raw) :
    D.later (x+q) (y+q) vis' v ↔ D.later x y vis v := by
  unfold later
  rw [show x+q-(y+q)=x-y by omega]
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨r,f,t⟩
    refine ⟨r-q,(same _).mpr (by rwa [Int.sub_add_cancel]),?_⟩
    rwa [show x-(r-q)=x+q-r by omega]
  rintro ⟨r,f,t⟩
  refine ⟨r+q,(same _).mp f,?_⟩
  rwa [show x+q-(r+q)=x-r by omega]

theorem Ports.atEast_shift (D : Ports U n)
    (same : ∀ r, vis r ↔ vis' (r+q)) (i : D.Item) (hit : L↔L') :
    D.atEast (x+q) vis' (i.shift q) L' ↔ D.atEast x vis i L := by
  simp only [atEast,Item.shift,Target.opening_shift,U.name_shift,hit]
  rw [show i.goal.opening+q-(x+q)=i.goal.opening-x by omega]
  cases k : i.onLeft with
  | some => rfl
  | none => simp only [Channel.laterSet,Channel.reject,
      Channel.later_shift _ same]

end
end GSH.Beacon
