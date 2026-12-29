module

public import GSH.High.Thin

@[expose] public section

/-!
Changing the origin of the grid computation commutes with resetting
and with its initial grid. Sorted signal lists are uniquely determined
by the set of signals.
-/

set_option autoImplicit false
namespace GSH.High
open GSH.Mix.Tiles

variable {P B h W l u x y z r j o : Int} {g g' : Grid} {s t : List Int}

def Moved (g g' : Grid) (j : Int) := ∀ x, g' (x+j) = (g x).move j

theorem periodic_moved (h P l j : Int) : Moved (periodic h P l) (periodic h P (l+j)) j := by
  intro x
  have F (S x l : Int) : first S (l+j) (x+j)=first S l x+j := by
    unfold first
    rw [show x+j-(l+j)=x-l by omega]
    omega
  have L (z : Int) : last h P (z+j) = last h P z+j := by unfold last; omega
  simp only [periodic,plain,F,L,Int.add_lt_add_iff_right]
  split <;> rfl

theorem plain_moved (P l j : Int) : Moved (plain P l) (plain P (l+j)) j := by
  intro x
  unfold plain first Tile.move
  rw [show x+j-(l+j)=x-l by omega]
  dsimp only
  congr 1
  omega

theorem Moved.join {d d' : Grid} (a : Moved g g' j) (b : Moved d d' j) (l : Int) :
    Moved (GSH.Mix.Tiles.join g d l) (GSH.Mix.Tiles.join g' d' (l+j)) j := by
  intro x
  simp only [GSH.Mix.Tiles.join,Int.add_lt_add_iff_right]
  split
  · exact a x
  · exact b x

theorem replace_moved (a : Moved g g' j) (P h W l r : Int) :
    Moved (replace P h W l r g) (replace P h W (l+j) (r+j) g') j := by
  have tail : endFill P W (l+j) (r+j)=endFill P W l r+j := by
    unfold endFill
    rw [show r+j-(l+j)=r-l by omega]
    omega
  unfold replace filled headGrid
  rw [tail]
  exact (((periodic_moved _ _ _ _).join (periodic_moved _ _ _ _) _).join
          (plain_moved _ _ _) _).join a _

theorem run_moved (b : Program P B) (o : Int) (s : List Int) (j : Int) :
    Moved (b.run o s) (b.run (o+j) (s.map (·+j))) j := by
  induction s with
  | nil => exact periodic_moved _ _ _ _
  | cons z s ih =>
    simp only [List.map_cons,Program.run,Program.reset]
    rw [show z+j-b.delay=z-b.delay+j by omega,
        show z+j-b.lead=z-b.lead+j by omega,ih _]
    exact replace_moved ih _ _ _ _ _

theorem sorted_unique (a : s.Pairwise (· < ·)) (b : t.Pairwise (· < ·))
    (same : ∀ i, i∈s ↔ i∈t) : s=t := by
  induction s generalizing t with
  | nil =>
    cases t with
    | nil => rfl
    | cons y t => exact False.elim (by simpa using same y)
  | cons x s ih =>
    cases t with
    | nil => exact False.elim (by simpa using same x)
    | cons y t =>
      obtain ⟨ax,as'⟩ := List.pairwise_cons.mp a
      obtain ⟨by',bt⟩ := List.pairwise_cons.mp b
      have e : x=y := by
        rcases List.mem_cons.mp ((same x).mp (List.mem_cons_self ..)) with eq|mem
        · exact eq
        have h := by' _ mem
        rcases List.mem_cons.mp ((same y).mpr (List.mem_cons_self ..)) with eq|mem'
        · exact eq.symm
        have := ax _ mem'
        omega
      subst y
      have sub : ∀ i, i∈s ↔ i∈t := by
        intro i
        have both := same i
        simp only [List.mem_cons] at both
        by_cases eq : i=x
        · exact ⟨fun m => False.elim (by have := ax _ m; omega),
            fun m => False.elim (by have := by' _ m; omega)⟩
        simp [eq] at both
        exact both
      rw [ih as' bt sub]

/-- Reduction to the visible portion only. -/
theorem trim_run (b : Program P B) (seen : x+b.delay<z) (query : x<z-b.lead)
    (a : s.Pairwise (· < ·)) (mem : z∈s)
    (apart : ∀ y, y∈s → y<z → y-b.delay<z-b.lead) (o o' : Int) :
    b.run o s x=b.run o' ((s.filter fun y => decide (x+b.delay<y ∧ y<z))++[z]) x := by
  obtain ⟨l,r,rfl,_⟩ := List.eq_append_cons_of_mem mem
  obtain ⟨_,sorted,cross⟩ := List.pairwise_append.mp a
  have before (y) (m : y∈l) : y<z := cross _ m _ (by simp)
  rw [b.from_both (o':=o') (fun y h => apart y (by simp [h]) (before y h)) a query seen]
  have split : ((l++z::r).filter fun y => decide (x+b.delay<y ∧ y<z))=
        (l.filter fun y => decide (x+b.delay<y)) := by
    apply sorted_unique (a.filter _) ((List.pairwise_append.mp a).1.filter _)
    intro i
    simp only [List.mem_filter,decide_eq_true_eq,List.mem_append,List.mem_cons]
    constructor
    · rintro ⟨hi,hk,hz⟩
      rcases hi with h|h|h
      · exact ⟨h,hk⟩
      · omega
      have := (List.pairwise_cons.mp sorted).1 _ h
      omega
    · exact fun ⟨m,ok⟩ => ⟨.inl m,ok,before i m⟩
  rw [split]


theorem run_cmp (b : Program P B) (seen : x+b.delay<z) (query : x<z-b.lead)
    (a : s.Pairwise (· < ·)) (a' : t.Pairwise (· < ·)) (mem : z∈s)
    (mem' : z+j∈t)
    (apart : ∀ y, y∈s → y<z → y-b.delay<z-b.lead)
    (apart' : ∀ y, y∈t → y<z+j → y-b.delay<z+j-b.lead)
    (same : ∀ y, x+b.delay<y → y<z → (y∈s ↔ y+j∈t)) :
    b.run 0 t (x+j) = (b.run 0 s x).move j := by
  have equal : (t.filter fun y => decide (x+j+b.delay<y ∧ y<z+j)) =
      (s.filter fun y => decide (x+b.delay<y ∧ y<z)).map (·+j) := by
    apply sorted_unique (a'.filter _) (List.pairwise_map.mpr
      ((a.filter _).imp (fun {_ _} h => by omega)))
    intro y
    simp only [List.mem_filter,decide_eq_true_eq,List.mem_map]
    constructor
    · rintro ⟨hit,lo,hi⟩
      have h := same (y-j) (by omega) (by omega)
      rw [Int.sub_add_cancel] at h
      exact ⟨_,⟨h.mpr hit,by omega,by omega⟩,by omega⟩
    · rintro ⟨v,⟨hv,lo,hi⟩,rfl⟩
      exact ⟨(same v lo hi).mp hv,by omega,by omega⟩
  rw [trim_run b (by omega) (by omega) a' mem' apart' 0 j,equal,
      trim_run b seen query a mem apart 0 0]
  have end' := run_moved b 0 ((s.filter fun y => decide (x+b.delay<y ∧ y<z))++[z]) j x
  simpa using end'

end GSH.High
