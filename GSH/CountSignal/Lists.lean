module

public import GSH.CountSignal.Placement

@[expose] public section

/-!
Bounded name lists. Each reported pair can suppress two
whole groups and up to four individual colors per group.
The core report belonging to the low offer can suppress
one further group. This leaves a free choice even if
both high reports are granted the larger coarse budget.
-/
set_option autoImplicit false
namespace GSH.CountClock
noncomputable section
open Classical Counter
variable {D E H X U : Type} {c : Nat}
    {n m u v w x y z q a b ξ η : Int}
variable {p : Plan E H X} {v₀ : Name D E H}
    {d : D} {e : E} {h : H} {j : X}


open Mix

theorem small_avoid {m n : Nat} {P : Fin n → Prop} (h : Mix.Small P m) (lt : m<n) :
    ∃ i, ¬P i := by
  obtain ⟨x,b,k⟩ := (h.image Fin.val).avoid (l:=List.range n) List.nodup_range
    (by rw [List.length_range];exact lt)
  exact ⟨⟨x,List.mem_range.mp b⟩,fun v => k ⟨_,v,rfl⟩⟩

abbrev Lists := Group → Fin 4 → Option Color

def Marked (l : Lists) (g : Group) (i : Color) : Prop := ∃ r, l g r=some i

theorem marked_small (l : Lists) (g : Group) : Mix.Small (Marked l g) 4 := by
  have t : Mix.Small (fun _ : Fin 4 => True) 4 := by
    refine ⟨List.finRange 4,by rw [List.length_finRange];decide,?_⟩
    intro x _
    refine List.mem_iff_getElem.mpr ⟨x.val,by rw [List.length_finRange];exact x.isLt,?_⟩
    rw [List.getElem_finRange]
    rfl
  have h : ∀ k : Fin 4, Mix.Small (fun y => l g k=some y) 1 := by
    intro k
    exact Mix.Small.unique (fun _ _ a b => Option.some.inj (a.symm.trans b))
  exact (t.bind (r:=fun k i => l g k=some i) (fun k _ => h k)).implies
    (by rintro x ⟨i,e⟩;exact ⟨i,trivial,e⟩)

theorem allocate (P : Group → Color → Prop) (s : ∀ g, Mix.Small (P g) 4) :
    ∃ l : Lists, ∀ g i, P g i → Marked l g i := by
  obtain ⟨f,d⟩ := axiomOfChoice (show ∀ g, ∃ l : List Color, l.length≤4 ∧ ∀ i, P g i → i ∈ l from s)
  refine ⟨fun g j => (f g)[j.val]?,?_⟩
  intro g i h
  obtain ⟨j,b,e⟩ := List.mem_iff_getElem.mp ((d g).2 i h)
  refine ⟨⟨j,Nat.lt_of_lt_of_le b (d g).1⟩,?_⟩
  exact (List.getElem?_eq_getElem b).trans (congrArg some e)

structure Screen where
  src : Option Group
  tgt : Option Group
  marks : Lists

namespace Screen
def absent : Screen := ⟨none,none,fun _ _ => none⟩
def fine (l : Lists) : Screen := ⟨none,none,l⟩
def blocked (s : Screen) (k : Group) := s.src=some k ∨ s.tgt=some k
def permits (s : Screen) (k : Group) (i : Color) :=
  ¬s.blocked k ∧ ¬Marked s.marks k i

theorem single (j : Option Group) : Mix.Small (fun x => j=some x) 1 :=
  Mix.Small.unique (fun _ _ a b => Option.some.inj (a.symm.trans b))

theorem group (s : Screen) : Mix.Small s.blocked 2 := (single s.src).or (single s.tgt)

theorem choice (s t : Screen) (j : Option Group) :
    ∃ k i, j≠some k ∧ s.permits k i ∧ t.permits k i := by
  obtain ⟨k,u⟩ := small_avoid ((single j).or ((group s).or (group t))) (by decide)
  obtain ⟨i,v⟩ := small_avoid ((marked_small s.marks k).or (marked_small t.marks k)) (by decide)
  exact ⟨k,i,fun h => u (.inl h),
    ⟨fun h => u (.inr (.inl h)), fun h => v (.inl h)⟩,
    ⟨fun h => u (.inr (.inr h)), fun h => v (.inr h)⟩⟩

end Screen
end
end GSH.CountClock

