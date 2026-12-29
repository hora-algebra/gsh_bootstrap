module

public import GSH.Survey.Certify
public import GSH.Service.Outer

@[expose] public section

/-! Regular comparison of a letter coordinate with the
position at a signed offset from a first failure. -/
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
variable (F : Almanac T R s C L Y)

def far (b q : Nat) (x : Int) (t : Tape A M Y g.d) (i : Nat) :=
  if a : ∃ r, Departure T R t i b q r then max i (a.choose+x:Int).toNat else i

theorem far_at (v : Departure T R t i b q r) (x : Int) :
    far (T:=T) (R:=R) b q x t i=max i (r+x:Int).toNat := by
  have a : ∃ r, Departure T R t i b q r := ⟨_,v⟩
  rw [far,dite_eq_left a,←v.unique a.choose_spec]

include F

theorem reaching (b q : Nat) (x : Int) :
    Arc (fun t i j => ∃ r, Departure T R (Y:=Y) t i b q r ∧ (r:Int)+x≤j) := by
  have v := arc F b q
  apply ((v.between (Arc.limit x.toNat)).two
    (v.further ((Arc.limit ((-x).toNat+1)).map Not))
      (fun a b => a ∨ (x≤0 ∧ b))).iff
  intro t i j _ _
  constructor
  · rintro (⟨r,_,_,d,l⟩|⟨_,r,_,_,d,l⟩)
    · exact ⟨r,d,by omega⟩
    · exact ⟨r,d,by omega⟩
  rintro ⟨r,d,l⟩
  by_cases a : r≤j
  · exact .inl ⟨r,by have := d.size;omega,a,d,by omega⟩
  exact .inr ⟨by omega,r,by omega,d.last,d,by omega⟩

theorem far_arc (b q : Nat) (x : Int) :
    Arc (fun (t : Tape A M Y g.d) i j => far (T:=T) (R:=R) b q x t i≤j) := by
  apply (((arc F b q).after.left).two (reaching (F:=F) b q x) (fun a b => a → b)).iff
  intro t i j le _
  constructor
  · intro h
    unfold far
    split
    next e =>
      have d := e.choose_spec
      obtain ⟨r,v,a⟩ := h ⟨_,by have := d.size;omega,d.last,d⟩
      rw [v.unique d] at a
      omega
    exact le
  rintro l ⟨r,_,_,d⟩
  rw [far_at d] at l
  exact ⟨_,d,by omega⟩

end
end GSH.Survey
