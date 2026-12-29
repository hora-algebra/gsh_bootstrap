module

public import GSH.Bulletin.Agreement

@[expose] public section

/-! Transfer the last letter of a prefix to the head of the
residual word inside a two-sided finite-state answer. -/
set_option autoImplicit false
namespace GSH.Mixed.Cold
open scoped Classical
noncomputable section
variable {A Y : Type}

namespace Bulletin

def move (f : List A → List A → Y) (x y : List A) :=
  f x.dropLast ((x.drop x.dropLast.length)++y)

theorem moved (f : List A → List A → Y) (x y : List A) (a : A) :
    move f (x++[a]) y=f x (a::y) := by rw [move,List.dropLast_concat,List.drop_left];rfl

theorem last (C : Capsule A) :
    Observable (fun x =>
      (C.act x.dropLast,C.act (x.drop x.dropLast.length))) := by
  let step (p : C.Prefix × C.Prefix) (a : A) := (p.1 ∘ p.2,C.add a)
  have obs := Observable.foldl (C.functions.prod C.functions) (id,id) step
  have eq : (fun x : List A => (C.act x.dropLast,C.act (x.drop x.dropLast.length)))=
      fun x : List A => x.foldl step (id,id) := by
    funext x
    induction x using Round.snoc with
    | nil => rfl
    | append_singleton x a ih =>
      simp only [List.foldl_append,List.dropLast_concat,List.drop_left,←ih]
      refine Prod.ext (funext fun z => ?_) rfl
      change C.act x z=C.act x.dropLast (C.act (x.drop x.dropLast.length) z)
      rw [←Capsule.act_append]
      have h : x.dropLast ++ x.drop x.dropLast.length=x := by
        rw [List.dropLast_eq_take,List.length_take,Nat.min_eq_left (by omega),List.take_append_drop]
      rw [h]
  rw [eq]
  exact obs

theorem backed {f : List A → List A → Y} (finite : Bilateral f) :
    Bilateral (move f) := by
  obtain ⟨C,h⟩ := finite
  apply ((Bilateral.left (last C)).two (Bilateral.right (Observable.of_read C)) Prod.mk).by_equal
  intro x y x' y' eq
  obtain ⟨eq,q⟩ := Prod.mk.inj eq
  obtain ⟨z,g⟩ := Prod.mk.inj eq
  unfold move
  exact h (congrFun z C.nil) (by rw [Capsule.read_append,Capsule.read_append,g,q])

end Bulletin
end
end GSH.Mixed.Cold

