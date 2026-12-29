module

public import GSH.Survey.Range

@[expose] public section

/-! Directed branches may point near a source or near a
distant first break. Their public names do not contain the
absolute position of the break. -/
set_option autoImplicit false
namespace GSH.Survey
open Mixed Mixed.Cold Mixed.Geom Mixed.Geom.Tape Mixed.PacketSpec Avoider Recall
open scoped Classical
noncomputable section
variable {A M V Y H E : Type} {T : Action A M V} {p : Param}
    {s : GSH.Sites.Scale} {g : RawScale} {R : Raw A g} {C : Code A M}
    {d L i j q r k z n : Nat} {F : Almanac T R s C L Y}
    {K : Dispatch.Service T p} {P : Pinning.Config E K.n K.τ}
    {S : Dispatch.Station K P} {t u : Tape A M Y g.d}
    {x y e : Int}
variable {b a : Nat}

abbrev Seed (s : GSH.Sites.Scale) (g : RawScale) := Fin (s.R+1) × Fin g.d

structure Route (s : GSH.Sites.Scale) (g : RawScale) where
  start : Option (Seed s g)
  offset : Int

variable (F : Almanac T R s C L Y)

def path (t : Tape A M Y g.d) (i : Nat) (h : Route s g) :=
  match h.start with
  | none => max i (i+h.offset:Int).toNat
  | some a => far (T:=T) (R:=R) a.1.val (a.2.val+1) h.offset t i

theorem forward (t : Tape A M Y g.d) (i : Nat) (v : Route s g) :
    i≤path (T:=T) (R:=R) t i v := by
  unfold path
  split
  · omega
  unfold far
  split <;> omega

include F in
theorem path_arc (v : Route s g) :
    Arc (fun (t : Tape A M Y g.d) i j => path (T:=T) (R:=R) t i v≤j) := by
  unfold path
  cases v.start
  · apply (Arc.limit v.offset.toNat).iff
    intro t i j _ _
    simp only
    omega
  exact far_arc (F:=F) _ _ _

variable {F} (h : F.SmoothCommon S t u i)
include h

theorem far_eq (near : b≤s.R) (pos : 0<q) (small : q≤g.d) :
    far (T:=T) (R:=R) b q x t i=far (T:=T) (R:=R) b q x u i := by
  by_cases yes : ∃ r, Departure T R t i b q r
  · obtain ⟨r,v⟩ := yes
    rw [far_at v,far_at (v.transfer h near pos small)]
  have no : ¬∃ r, Departure T R u i b q r := by
    rintro ⟨r,v⟩
    exact yes ⟨r,v.transfer h.symm near pos small⟩
  rw [far,far,dite_eq_right yes,dite_eq_right no]

theorem path_eq (v : Route s g) :
    path (T:=T) (R:=R) t i v=path (T:=T) (R:=R) u i v := by
  unfold path
  cases v.start
  · rfl
  next b => exact far_eq h (Nat.le_of_lt_succ b.1.isLt) (Nat.succ_pos b.2.val) b.2.isLt

end
end GSH.Survey
