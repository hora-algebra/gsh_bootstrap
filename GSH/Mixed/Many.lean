module

public import GSH.Mixed.Paired

@[expose] public section

/-!
Projection of ordered marks, allowing coincident marks. These
closures concern recognizers of auxiliary histories only.
-/
set_option autoImplicit false
namespace GSH.Mixed.Cold
open scoped Classical
noncomputable section
universe u v w

variable {A : Type} {R : Sort u} {S : Sort v} {U : Sort w}

namespace Capsule
variable {C : Capsule A}

theorem unmark {x y : List A} (e : C.cuts.read x=C.cuts.read y) :
    C.read x=C.read y := by rw [←C.whole,←C.whole y,e]

theorem relocate {x y p q : List A} (e : C.cuts.read x=C.cuts.read y)
    (eq : x=p++q) :
    ∃ r s, y=r++s ∧ C.read p=C.read r ∧ C.read q=C.read s := by
  by_cases z : p=[]
  · subst p
    rw [List.nil_append] at eq
    subst x
    exact ⟨[],y,rfl,rfl,unmark e⟩
  have h := (C.marked x (C.read p) (C.read q)).mpr ⟨p,q,eq,z,rfl,rfl⟩
  rw [e] at h
  obtain ⟨r,s,k,_,l,t⟩ := (C.marked _ _ _).mp h
  exact ⟨r,s,k,l,t⟩

def Reads3 (C : Capsule A) (p : List A → List A → List A → R) :=
  ∀ ⦃a b c x y z⦄, C.read a=C.read x → C.read b=C.read y → C.read c=C.read z →
    p a b c=p x y z

def Reads4 (C : Capsule A) (p : List A → List A → List A → List A → R) :=
  ∀ ⦃a b c d x y z w⦄, C.read a=C.read x → C.read b=C.read y →
    C.read c=C.read z → C.read d=C.read w → p a b c d=p x y z w

end Capsule

def Tri (p : List A → List A → List A → R) := ∃ C : Capsule A, C.Reads3 p
def Quad (p : List A → List A → List A → List A → R) := ∃ C : Capsule A, C.Reads4 p

namespace Tri
variable {f : List A → List A → List A → R}

theorem map (h : Tri f) (k : R → U) : Tri (fun x y z => k (f x y z)) := by
  obtain ⟨C,t⟩ := h
  exact ⟨C,fun _ _ _ _ _ _ a b c => congrArg k (t a b c)⟩

theorem two {g : List A → List A → List A → S} (a : Tri f) (b : Tri g)
    (k : R → S → U) : Tri (fun x y z => k (f x y z) (g x y z)) := by
  obtain ⟨C,t⟩ := a
  obtain ⟨D,s⟩ := b
  refine ⟨C.pair D,?_⟩
  intro i j m x y z e p q
  rw [Capsule.pair_read,Capsule.pair_read] at e p q
  dsimp only
  rw [t (congrArg Prod.fst e) (congrArg Prod.fst p) (congrArg Prod.fst q),
      s (congrArg Prod.snd e) (congrArg Prod.snd p) (congrArg Prod.snd q)]

theorem families {I : Type} (hi : Listed I) {p : List A → List A → List A → I → R}
    (ok : ∀ i, Tri (fun x y z => p x y z i)) : Tri p := by
  let C i := (ok i).choose
  refine ⟨Capsule.all hi C,?_⟩
  intro j k m x y z e h t
  funext i
  apply (ok i).choose_spec
  · simpa only [Capsule.all_read] using congrFun e i
  · simpa only [Capsule.all_read] using congrFun h i
  · simpa only [Capsule.all_read] using congrFun t i

theorem project {p : List A → List A → List A → Prop} (ok : Tri p) :
    Bilateral (fun x y => ∃ a b, x=a++b ∧ p a b y) := by
  obtain ⟨C,h⟩ := ok
  refine ⟨C.cuts,?_⟩
  intro x y z w e g
  have mv {x y z w : List A} (e : C.cuts.read x=C.cuts.read y)
      (g : C.cuts.read z=C.cuts.read w) (v : ∃ a b, x=a++b ∧ p a b z) :
      ∃ a b, y=a++b ∧ p a b w := by
    obtain ⟨a,b,u,t⟩ := v
    obtain ⟨i,j,k,f,r⟩ := Capsule.relocate e u
    exact ⟨i,j,k,h f r (Capsule.unmark g) ▸ t⟩
  exact propext ⟨mv e g,mv e.symm g.symm⟩

theorem rotate (h : Tri f) : Tri (fun x y z => f z x y) := by
  obtain ⟨C,t⟩ := h
  exact ⟨C,fun _ _ _ _ _ _ a b c => t c a b⟩

end Tri

end
end GSH.Mixed.Cold
