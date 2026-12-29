module

public import GSH.Mix.Shift

@[expose] public section

/-!
A grid is a tiling of the integer line by intervals of length P
or P+1, with the longer starts spaced by B. Consequences for
pairwise angular comparisons use no construction-specific facts.
-/

set_option autoImplicit false
namespace GSH.Mix.Tiles

structure Tile where
  start : Int
  extra : Int
  deriving DecidableEq

abbrev Grid := Int → Tile
def Tile.finish (T : Tile) (P : Int) := T.start+P+T.extra
def Tile.contains (T : Tile) (P x : Int) := T.start≤x ∧ x<T.finish P
def Tile.move (T : Tile) (a : Int) : Tile := ⟨T.start+a,T.extra⟩

structure Valid (P B : Int) (w : Grid) : Prop where
  pos : 0<P
  bit : ∀ x, (w x).extra=0 ∨ (w x).extra=1
  inside : ∀ x, (w x).contains P x
  same : ∀ x y, (w x).contains P y → w y=w x
  space : ∀ x y, (w x).extra=1 → (w y).extra=1 →
    (w x).start<(w y).start → (w x).start+B≤(w y).start

variable {P B x y z : Int} {w : Grid}
namespace Valid
variable (a : Valid P B w)
include a

theorem bounds (x : Int) : (w x).start≤x ∧ x≤(w x).start+P := by
  have h := a.inside x
  have := a.bit x
  unfold Tile.contains Tile.finish at h
  omega

theorem start (x : Int) : w (w x).start=w x := by
  apply a.same
  have := a.bit x
  have := a.pos
  unfold Tile.contains Tile.finish
  omega

theorem before (lt : x<y) : (w x).start≤(w y).start := by
  by_cases rev : (w y).start≤(w x).start
  · have lo := (a.inside x).1
    have hi := (a.inside y).2
    have same := a.same y x ⟨by omega,by omega⟩
    rw [same]
    omega
  omega

theorem ordered (diff : (w x).start<(w y).start) : (w x).finish P≤(w y).start := by
  by_cases rev : (w y).start<(w x).finish P
  · have eq := a.same x (w y).start ⟨Int.le_of_lt diff,rev⟩
    rw [a.start] at eq
    rw [eq] at diff
    omega
  omega

theorem eq_start (eq : (w x).start=(w y).start) : w x=w y := by
  have a₀ := a.start x
  rw [eq,a.start] at a₀
  exact a₀.symm

theorem next (x : Int) : (w ((w x).finish P)).start=(w x).finish P := by
  have pos := a.pos
  let t := (w x).finish P
  have here := a.inside x
  have h : x<t := here.2
  have gap := a.before h
  have b := a.inside t
  by_cases same : (w x).start=(w t).start
  · rw [←a.eq_start same] at b
    exact False.elim (Int.lt_irrefl t b.2)
  have order := a.ordered (show (w x).start<(w t).start by omega)
  exact Int.le_antisymm b.1 order

/-- Follow the intervening whole tiles. The final assertion records
a start responsible for any nonzero excess. -/
theorem advance (order : (w x).start≤(w y).start)
    (narrow : (w y).start<(w x).start+B) :
    ∃ k e, (w y).start-(w x).start=k*P+e ∧ 0≤e ∧ e≤1 ∧
      (e=1 → ∃ z, (w z).extra=1 ∧ (w x).start≤(w z).start ∧
             (w z).start<(w y).start) := by
  let n := ((w y).start-(w x).start).toNat
  have expr : ((w y).start-(w x).start).toNat=n := rfl
  clear_value n
  induction n using Nat.strongRecOn generalizing x with
  | ind n ih =>
    by_cases equal : (w x).start=(w y).start
    · exact ⟨0,0,by rw [equal,Int.zero_mul];omega,by omega,by omega,by omega⟩
    let t := (w x).finish P
    have next : (w t).start=t := a.next x
    have up : (w x).start<(w t).start := by
      rw [next]
      unfold t Tile.finish
      have := a.bit x
      have := a.pos
      omega
    have before := a.ordered (show (w x).start<(w y).start by omega)
    have end₀ : (w t).start≤(w y).start := by rw [next]; exact before
    obtain ⟨k,e,eq,lo,hi,reason⟩ :=
      ih ((w y).start-(w t).start).toNat (by omega) end₀ (by omega) rfl
    have link : (w t).start=(w x).start+P+(w x).extra := next
    have bit := a.bit x
    have safe : e+(w x).extra≤1 := by
      by_cases two : 1<e+(w x).extra
      · obtain ⟨z,ext,a₀,a₁⟩ := reason (by omega)
        have := a.space x z (by omega) ext (by omega)
        omega
      omega
    refine ⟨k+1,e+(w x).extra,?_,by omega,safe,?_⟩
    · rw [Int.add_mul,Int.one_mul]
      omega
    · intro yes
      by_cases e₀ : e=1
      · obtain ⟨z,ext,a₀,a₁⟩ := reason e₀
        exact ⟨z,ext,by omega,a₁⟩
      exact ⟨x,by omega,by omega,by omega⟩

theorem drift (near : x+P<y+B ∧ y+P<x+B) :
    ∃ k e, (w x).start-(w y).start=k*P+e ∧ -1≤e ∧ e≤1 := by
  have hi := a.bounds x
  have lo := a.bounds y
  by_cases before : (w y).start≤(w x).start
  · obtain ⟨k,e,h,l,u,_⟩ := a.advance before (by omega)
    exact ⟨k,e,h,by omega,u⟩
  obtain ⟨k,e,h,l,u,_⟩ := a.advance (show (w x).start≤(w y).start by omega) (by omega)
  exact ⟨-k,-e,by rw [Int.neg_mul];omega,by omega,by omega⟩

end Valid

def join (l r : Grid) (u : Int) : Grid := fun x => if x<u then l x else r x

variable {l r : Grid} {u : Int}

theorem join_left (lt : x<u) : join l r u x=l x := by simp [join,lt]
theorem join_right (ge : u≤x) : join l r u x=r x := by
  simp [join,show ¬x<u by omega]

theorem splice (left : Valid P B l) (right : Valid P B r)
    (end₀ : (l u).start=u) (end₁ : (r u).start=u)
    (gap : ∀ x y, x<u → u≤y → (l x).extra=1 → (r y).extra=1 →
          (l x).start+B≤(r y).start) :
    Valid P B (join l r u) := by
  have prev : ∀ x, x<u → (l x).finish P ≤ u := by
    intro x before
    have start := (left.bounds x).1
    have bound := left.ordered (show (l x).start<(l u).start by omega)
    omega
  have next : ∀ y, u≤y → u≤(r y).start := by
    intro y after
    by_cases eq : u=y
    · subst y; omega
    have := right.before (show u<y by omega)
    omega
  refine ⟨left.pos,?_,?_,?_,?_⟩
  · intro x
    by_cases lt : x<u
    · rw [join_left lt]; exact left.bit x
    · rw [join_right (by omega)]; exact right.bit x
  · intro x
    by_cases lt : x<u
    · rw [join_left lt]; exact left.inside x
    · rw [join_right (by omega)]; exact right.inside x
  · intro x y inside
    by_cases lt : x<u
    · rw [join_left lt] at inside ⊢
      have hi := prev x lt
      have bound := inside.2
      rw [join_left (show y<u by omega)]
      exact left.same _ _ inside
    · have ge : u≤x := by omega
      rw [join_right ge] at inside ⊢
      have lo := next x ge
      have bound := inside.1
      rw [join_right (show u≤y by omega)]
      exact right.same _ _ inside
  · intro x y a b h
    by_cases x₀ : x<u
    · rw [join_left x₀] at a h ⊢
      by_cases y₀ : y<u
      · rw [join_left y₀] at b h ⊢
        exact left.space _ _ a b h
      · rw [join_right (show u≤y by omega)] at b h ⊢
        exact gap _ _ x₀ (by omega) a b
    · have x₁ : u≤x := by omega
      rw [join_right x₁] at a h ⊢
      by_cases y₀ : y<u
      · rw [join_left y₀] at b h ⊢
        have := (left.bounds y).1
        have := next _ x₁
        omega
      · rw [join_right (show u≤y by omega)] at b h ⊢
        exact right.space _ _ a b h

end GSH.Mix.Tiles
