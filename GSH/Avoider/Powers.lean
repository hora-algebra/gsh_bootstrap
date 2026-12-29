module

public import GSH.Avoider.Offers
public import GSH.Avoider.Words

@[expose] public section

/-! Avoiding all m-th powers of nonempty words of length at most d
is a hereditary star-free restriction, for every d and m. -/
set_option autoImplicit false
namespace GSH.Avoider
open scoped Classical
variable {α : Type} {d m : Nat}

theorem avoid_hereditary : Hereditary (avoid α d m) := by
  intro u v h
  constructor
  · intro p lo hi x y eq
    apply h p lo hi x (y++v)
    rw [eq,List.append_assoc,List.append_assoc]
  intro p lo hi x y eq
  apply h p lo hi (u++x) y
  rw [eq,List.append_assoc]

theorem universal : AtMost 0 (fun _ : Word α => True) := by
  have eq : (fun _ : Word α => True)=neg (fun _ => False) := by
    apply GSH.ext
    simp [neg]
  rw [eq]
  exact AtMost.empty.compl

theorem contains (p : Word α) :
    AtMost 0 (fun w => ∃ x y, w=x++(p++y)) := by
  have eq : (fun w => ∃ x y, w=x++(p++y))=
      join (fun _ => True) (join (fun z => z=p) (fun _ => True)) := by
    apply GSH.ext
    intro w
    constructor
    · rintro ⟨x,y,rfl⟩
      exact ⟨x,_,trivial,⟨p,y,rfl,trivial,rfl⟩,rfl⟩
    rintro ⟨x,_,_,⟨_,y,rfl,_,rfl⟩,rfl⟩
    exact ⟨x,y,rfl⟩
  rw [eq]
  exact universal.cat ((AtMost.singleton p).cat universal)

theorem avoid_height (ha : Listed α) : AtMost 0 (avoid α d m) := by
  obtain ⟨l,all⟩ := ha
  let bad := fun (p w : Word α) => 1≤p.length ∧ p.length≤d ∧ ∃ x y, w=x++(power p m++y)
  have each : ∀ p, AtMost 0 (bad p) := by
    intro p
    by_cases good : 1≤p.length ∧ p.length≤d
    · simp only [bad,good.1,good.2,true_and]
      exact contains _
    have eq : bad p=(fun _ => False) := by
      apply GSH.ext
      exact fun _ => ⟨fun h => good ⟨h.1,h.2.1⟩,False.elim⟩
    rw [eq]; exact AtMost.empty
  have eq : avoid α d m=neg (fun w => ∃ p ∈ boundedWords l d, bad p w) := by
    apply GSH.ext
    intro w
    constructor
    · rintro h ⟨p,_,pos,bound,x,y,eq⟩
      exact h p pos bound x y eq
    intro no p pos bound x y eq
    exact no ⟨p,mem_boundedWords all bound,pos,bound,x,y,eq⟩
  rw [eq]
  exact (AtMost.unionList _ _ each).compl

end GSH.Avoider
