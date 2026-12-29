module

public import GSH.GuardBook.Keys

@[expose] public section

/-!
An inner tag pins exactly the basic coordinates of its left
guard. It does this independently of every choice made after
the first module. The address coordinates remain free here.
-/
set_option autoImplicit false
namespace GSH.GuardBook
noncomputable section
open Classical
variable {A P R I : Type} {x y z w u v h : Int}
variable {s : Scale} {i : I} {a : A} {p : P} {o : R}
open Pack
variable {m n : Key A P R I} {d l r : Vec (Place A P R I)}


theorem left_range (v : m.Left s l) : ∀ i, Signed s.b (l i) :=
  fun i => Shape.left_bound (v i)

theorem right_range (v : m.Right s r) : ∀ i, Signed s.b (r i) :=
  fun i => Shape.right_bound (v i)

theorem united (v : m.Left s l) (u : m.Right s r) :
    ∀ i, Digit s.b (valSum l r i) := fun i => Shape.compatible (v i) (u i)

theorem fill {J : Type} (g : J → Shape s) (t : Vec J)
    (h : ∀ i, Digit s.b (t i)) :
    ∃ l r : Vec J, (∀ i, (g i).L (l i)) ∧ (∀ i, (g i).R (r i)) ∧ valSum l r=t := by
  have ex (j : J) : ∃ w : Int × Int,
      (g j).L w.1 ∧ (g j).R w.2 ∧ w.1+w.2=t j := by
    obtain ⟨a,b,u,v,e⟩ := (g j).full (h j)
    exact ⟨(a,b),u,v,e⟩
  obtain ⟨f,e⟩ := axiomOfChoice ex
  exact ⟨fun i => (f i).1,fun i => (f i).2,fun i => (e i).1,fun i => (e i).2.1,
    funext fun i => (e i).2.2⟩

abbrev Code (s : Scale) := {x : Int // Signed s.b x}
abbrev Summary (s : Scale) (A P R : Type) := Basic A P R → Code s
def Summary.zero (s : Scale) : Summary s A P R :=
  fun _ => ⟨0,Stages.basic_signed s.zero⟩

def Pins (c : Summary s A P R) (l : Vec (Place A P R I)) :=
  ∀ j, l (.inl j)=(c j).val

theorem records (o : R) (b : Params A P) (d : Vec (Place A P R I))
    (v : ∀ j, Digit s.b (d j)) :
    ∃ c : Summary s A P R, ∀ i : I, ∃ l r : Vec (Place A P R I),
      (first o b i).Left s l ∧ Pins c l ∧ (first o b i).Right s r ∧ valSum l r=d := by
  obtain ⟨x,y,a,t,e⟩ := fill ((primary o b).basic s) (fun j => d (.inl j))
    (fun _ => v _)
  refine ⟨fun j => ⟨x j,Shape.left_bound (a j)⟩,?_⟩
  intro i
  let m := first o b i
  obtain ⟨l,r,u,w,k⟩ := fill (fun j : Far A I => m.address s j.1 j.2)
    (fun j => d (.inr j)) (fun _ => v _)
  refine ⟨Sum.elim x l,Sum.elim y r,?_,fun _ => rfl,?_,?_⟩
  · rintro (j|⟨q,f⟩)
    · exact a j
    · exact u (q,f)
  · rintro (j|⟨q,f⟩)
    · exact t j
    · exact w (q,f)
  · funext j
    cases j with
    | inl q => exact congrFun e q
    | inr q => exact congrFun k q

end
end GSH.GuardBook

