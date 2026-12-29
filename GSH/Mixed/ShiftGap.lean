module

public import GSH.Mixed.Third

@[expose] public section

/-!
From a marked integer gap, quantify a tape cut at a prescribed
letter offset. All choices at the same gap are admitted.
-/
set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Avoider
open scoped Classical
noncomputable section

variable {α M D : Type} {d : Nat}

def AtGap (p : Tape α M D d → Tape α M D d → Prop)
    (t : Tape α M D d) (n : Nat) :=
  ∃ l r, t=l++r ∧ Tape.width l=n ∧ p l r

namespace Probe

theorem gap {p : Tape α M D d → Tape α M D d → Prop}
    (ok : Bilateral p) : Probe (AtGap p) := by
  intro j
  have before := ((Tri.ignoreLast (Bilateral.back_test (α:=α) (M:=M) (D:=D) (d:=d) j)).two
    (Tri.combineRight ok) And).project
  have after := ((Tri.ignoreLast (Bilateral.forward_test (α:=α) (M:=M) (D:=D) (d:=d) j)).two
    (Tri.combineLeft ok) And).projectLater
  have h (x y : Tape α M D d) :
      AtGap p (x++y) (Tape.width x+j).toNat =
      ((∃ a b, x=a++b ∧ Tape.width a=((Tape.width (a++b)+j).toNat:Int) ∧ p a (b++y)) ∨
       (∃ a b, y=a++b ∧ Tape.width (x++a)=((Tape.width x+j).toNat:Int) ∧ p (x++a) b)) := by
    apply propext
    constructor
    · rintro ⟨l,r,e,c,b⟩
      rcases List.append_eq_append_iff.mp e with ⟨u,u1,u2⟩|⟨u,u1,u2⟩
      · subst l y
        exact .inr ⟨_,_,rfl,c,b⟩
      · subst x r
        exact .inl ⟨_,_,rfl,c,b⟩

    · rintro (⟨a,b,rfl,c,u⟩|⟨a,b,rfl,c,u⟩)
      · exact ⟨_,_,List.append_assoc _ _ _,c,u⟩
      exact ⟨_,_,(List.append_assoc _ _ _).symm,c,u⟩
  simp only [h]
  exact before.two after Or

theorem occurrence {p : Symbol α M D d → Prop} {f : Tape α M D d → Prop}
    (reg : Observable f) :
    Probe (fun t n => ∃ u a v, t=u++a::v ∧ Tape.width u=n ∧ p a ∧ f v) := by
  have h := gap (Bilateral.right (Observable.headed p reg))
  have e (t : Tape α M D d) (n : Nat) :
      AtGap (fun _ r => ∃ a v, r=a::v ∧ p a ∧ f v) t n =
        (∃ u a v, t=u++a::v ∧ Tape.width u=n ∧ p a ∧ f v) := by
    apply propext
    constructor
    · rintro ⟨u,_,t,w,a,v,rfl,k⟩; exact ⟨_,_,_,t,w,k⟩
    · rintro ⟨u,a,v,t,w,k⟩; exact ⟨_,_,t,w,_,_,rfl,k⟩
  simpa only [funext (fun t => funext (e t))] using h

end Probe
end
end GSH.Mixed.Cold
