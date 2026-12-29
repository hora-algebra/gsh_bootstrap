module

public import GSH.Beacon.Calibrate
public import GSH.Mixed.PacketListed

@[expose] public section

/-!
Encode the earlier and later partner sets of §20.1 by their
answers on every possible weak comparison. This avoids any
order on simultaneously recorded entries. No pilot field
appears in these answers.
-/
set_option autoImplicit false
namespace GSH.Beacon
open Mix Mix.Residues Mix.Addresses Mix.Carry
open scoped Classical
noncomputable section
open Mixed.PacketSpec
variable {A : Type} {p : Param}
open GSH.Stages (listed_pi listed_inj)

namespace Tables
variable (T : Tables p)

abbrev Point := Fin T.total.toNat
abbrev Index :=
  ((T.Point × Color p × T.Point) ⊕
   (T.Point × Color p × Mask p × T.Point)) ⊕
   (T.Point × T.Point × Color p × Color p × Mask p)
abbrev Answers := T.Index → Prop

theorem listed : Listed T.Answers := by
  have b : Listed T.Point := Listed.fin _
  have u := b.prod ((color p).prod b)
  have v := b.prod ((color p).prod ((mask p).prod b))
  have w := b.prod (b.prod ((color p).prod ((color p).prod (mask p))))
  exact listed_pi ((u.sumType v).sumType w) (fun _ => props)

def unit (x : Int) : T.Point :=
  ⟨(x%T.total).toNat,by have := T.pos; have := Int.emod_lt_of_pos x T.pos; omega⟩

theorem unit_eq (x y : Int) :
    T.unit x=T.unit y ↔ x%T.total=y%T.total := by
  constructor
  · intro a
    have := congrArg Fin.val a
    have := Int.emod_nonneg x (Int.ne_of_gt T.pos)
    have := Int.emod_nonneg y (Int.ne_of_gt T.pos)
    simp only [unit] at *
    omega
  · intro h
    exact Fin.ext (congrArg Int.toNat h)

def name (d : Int) : Target p → T.Index
  | .first l u h => .inl (.inl (T.unit (l-d),u,T.unit (h-d)))
  | .last r v Z h => .inl (.inr (T.unit (r-d),v,Z,T.unit (h-d)))
  | .pair l r u v Z => .inr (T.unit (l-d),T.unit (r-d),u,v,Z)

theorem stable {d e : Int} (h : d%T.total=e%T.total) :
    T.name d=T.name e := by
  have eq (x : Int) := (T.unit_eq (x-d) (x-e)).mpr (congr_sub rfl h)
  funext i
  cases i <;> simp only [name,eq]

theorem same {d : Int} {i j : Target p} (h : T.name d i=T.name d j)
    (e : Back p) (f : Ahead p) :
    (T.past i e ↔ T.past j e) ∧ (T.tests i f ↔ T.tests j f) := by
  have eq {a b : Int} (u : (a-d)%T.total=(b-d)%T.total) :
      a%T.total=b%T.total := by
    have step := congr_add (u:=d) u rfl
    simpa only [Int.sub_add_cancel] using step
  have before {a b : Int} (u : (a-d)%T.total=(b-d)%T.total) (t : Int) :
      (a-t)%T.U.order=(b-t)%T.U.order := congr_sub (down (eq u) T.weak.1) rfl
  have after {a b : Int} (u : (a-d)%T.total=(b-d)%T.total) (t : Int) :
      (t-a)%T.U.order=(t-b)%T.U.order := congr_sub rfl (down (eq u) T.weak.1)
  have front {a b : Int} (u : (a-d)%T.total=(b-d)%T.total) (t : Int) :
      (a-t)%T.V.order=(b-t)%T.V.order := congr_sub (down (eq u) T.weak.2) rfl
  have rear {a b : Int} (u : (a-d)%T.total=(b-d)%T.total) (t : Int) :
      (t-a)%T.V.order=(t-b)%T.V.order := congr_sub rfl (down (eq u) T.weak.2)
  cases i <;> cases j <;> simp only [name,Sum.inl.injEq,Sum.inr.injEq,reduceCtorEq,
    Prod.mk.injEq,unit_eq] at h
  all_goals try contradiction
  · obtain ⟨a,rfl,b⟩ := h
    cases e <;> cases f <;> simp [past,tests,before a,after b]
  · obtain ⟨a,rfl,rfl,b⟩ := h
    cases e <;> cases f <;> simp [past,tests,rear a,front b]
  · obtain ⟨_,_,rfl,rfl,rfl⟩ := h
    cases e <;> cases f <;> simp [past,tests]

def west (d : Int) (W : Back p → Prop) : T.Answers :=
  fun k => ∀ i, T.name d i=k → ∀ e, W e → T.past i e

def east (d : Int) (Z : Ahead p → Prop) : T.Answers :=
  fun k => ∀ i, T.name d i=k → ∀ f, Z f → T.tests i f

theorem fixed {d e : Int} (h : d%T.total=e%T.total) :
    T.west d=T.west e ∧ T.east d=T.east e := by
  unfold west east; rw [T.stable h]; exact ⟨rfl,rfl⟩

theorem actual (d : Int) (W : Back p → Prop) (Z : Ahead p → Prop) (i : Target p) :
    T.west d W (T.name d i) ∧ T.east d Z (T.name d i) ↔ T.admissible W Z i := by
  constructor
  · exact fun h => ⟨h.1 _ rfl,h.2 _ rfl⟩
  · intro h
    exact ⟨fun j eq e he => ((T.same eq e (.single 0)).1).mpr (h.1 _ he),
      fun j eq f hf => ((T.same eq (.single 0) f).2).mpr (h.2 _ hf)⟩

end Tables

end
end GSH.Beacon
