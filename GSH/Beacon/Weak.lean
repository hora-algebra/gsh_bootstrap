module

public import GSH.Beacon.Ordinary

@[expose] public section

/-!
Unilateral observations in §§19.4 and 20.1. Only the three
types of prior partner and the two types of later partner enter
the comparison. Neither list contains a pilot address.
-/
set_option autoImplicit false
namespace GSH.Beacon
open Mix Mix.Residues Mix.Addresses Mix.Carry
open scoped Classical
noncomputable section
open Mixed.PacketSpec
variable {A : Type} {p : Param}

inductive Back (p : Param) where
  | single (h : Int)
  | right (endAt : Int) (v : Color p) (Z : Mask p)

inductive Ahead (p : Param) where
  | single (h : Int)
  | left (start : Int) (u : Color p)

inductive Target (p : Param) where
  | first (start : Int) (u : Color p) (h : Int)
  | last (endAt : Int) (v : Color p) (Z : Mask p) (h : Int)
  | pair (start endAt : Int) (u v : Color p) (Z : Mask p)

namespace Target

def sign : Target p → Fin 3
  | .first .. => 0
  | .last .. => 1
  | .pair .. => 2

def back : Target p → Back p
  | .first _ _ h => .single h
  | .last r v Z _ | .pair _ r _ v Z => .right r v Z

def ahead : Target p → Ahead p
  | .first l u _ | .pair l _ u _ _ => .left l u
  | .last _ _ _ h => .single h

def opening : Target p → Int
  | .first l .. | .pair l .. => l
  | .last _ _ _ h => h

def finish : Target p → Int
  | .last r .. | .pair _ r .. => r
  | .first _ _ h => h

end Target

namespace Tables
variable (T : Tables p) {i j : Target p}

def tests : Target p → Ahead p → Prop
  | .first _ _ h, .left l u => T.U.E ((l-h)%T.U.order) u
  | .last r v .., .single h => ¬T.V.E ((h-r)%T.V.order) v
  | .pair _ _ _ _ Z, .left _ u => Z.val u
  | _, _ => True

def past : Target p → Back p → Prop
  | .first l u _, .single h => ¬T.U.E ((l-h)%T.U.order) u
  | .last _ _ _ h, .right r v _ => T.V.E ((h-r)%T.V.order) v
  | .pair _ _ u _ _, .right _ _ Z => ¬Z.val u
  | _, _ => True

theorem opposition (same : i.sign=j.sign) (a : T.tests i j.ahead) (b : T.past j i.back) :
    False := by
  cases i <;> cases j <;> simp [Target.sign,Target.ahead,Target.back,tests,past] at same a b
  all_goals contradiction

def admissible (L : Back p → Prop) (R : Ahead p → Prop) (i : Target p) :=
  (∀ e, L e → T.past i e) ∧ (∀ f, R f → T.tests i f)

theorem conflict {L L' : Back p → Prop} {R R' : Ahead p → Prop}
    (same : i.sign=j.sign) (a : T.admissible L R i) (b : T.admissible L' R' j)
    (x : R j.ahead) (y : L' i.back) : False :=
  T.opposition same (a.2 _ x) (b.1 _ y)

theorem shrink {L L' : Back p → Prop} {R R' : Ahead p → Prop}
    (a : T.admissible L R i) (l : ∀ e, L' e → L e) (r : ∀ e, R' e → R e) :
    T.admissible L' R' i :=
  ⟨fun e u => a.1 e (l e u),fun f u => a.2 f (r f u)⟩

def noColor (p : Param) : Mask p :=
  ⟨fun _ => False,Mix.Small.empty (fun _ h => h)⟩

def deny (l : Int) : Back p → Mask p
  | .single h => ⟨_,T.U.width ((l-h)%T.U.order)⟩
  | .right _ _ Z => Z

def forbid (r : Int) : Ahead p → Mask p
  | .single h => ⟨_,T.V.width ((h-r)%T.V.order)⟩
  | .left .. => noColor p

def report : Ahead p → Color p
  | .left _ u => u
  | .single _ => ⟨0,by omega⟩

theorem receive {L : Back p → Prop} (l : Int) (small : Mix.Small L p.B) :
    ∃ u, ∀ e, L e → (∀ h, T.past (.first l u h) e) ∧
      (∀ r v Z, T.past (.pair l r u v Z) e) := by
  obtain ⟨u,ok⟩ := free (T.deny l) small
  refine ⟨u,fun e he => ?_⟩
  have no := ok e he
  cases e
  · exact ⟨fun _ => no,fun _ _ _ => trivial⟩
  · exact ⟨fun _ => trivial,fun _ _ _ => no⟩

theorem transmit {R : Ahead p → Prop} (r : Int) (small : Mix.Small R p.B) :
    ∃ v Z, ∀ e, R e → (∀ h, T.tests (.last r v Z h) e) ∧
      (∀ l u, T.tests (.pair l r u v Z) e) := by
  obtain ⟨v,ok⟩ := free (T.forbid r) small
  let Z : Mask p := ⟨_,small.image report⟩
  refine ⟨v,Z,fun e he => ?_⟩
  have yes : Z.val (report e) := ⟨_,he,rfl⟩
  have no := ok e he
  cases e
  · exact ⟨fun _ => no,fun _ _ => trivial⟩
  · exact ⟨fun _ => trivial,fun _ _ => yes⟩

def allU : Ahead p → Need (Color p)
  | .left l u => ⟨l,false,u⟩
  | .single _ => ⟨0,false,⟨0,by omega⟩⟩

def allV : Back p → Need (Color p)
  | .right r v _ => ⟨-r,true,v⟩
  | .single _ => ⟨0,true,⟨0,by omega⟩⟩

theorem passedU {a : Ahead p} {d : Int} (l : Int) (u : Color p)
    (h : T.U.E ((allU a).atCut d%T.U.order) (allU a).val) :
    T.tests (.first l u d) a := by
  cases a
  · trivial
  · exact h

theorem passedV {a : Back p} {d : Int} (r : Int) (v : Color p) (Z : Mask p)
    (h : T.V.E ((allV a).atCut d%T.V.order) (allV a).val) :
    T.past (.last r v Z d) a := by
  cases a with
  | single => trivial
  | right x y W =>
    simp only [allV,Need.atCut,ite_true,show -x+d=d-x by omega] at h
    exact h

end Tables

end
end GSH.Beacon
