module

public import GSH.Mix.PeriodicGrid

@[expose] public section

/-!
The deterministic fill and one delayed signal, §§5.2 and 11.5. If
the interval has remainder v, its initial v batches each have W tiles
with only the last extended. The rest of the fill is ordinary.
-/

set_option autoImplicit false
namespace GSH.Mix.Tiles
open GSH.Mix.Residues

structure Size (P B h W : Int) : Prop where
  positive : 0<P
  long : 1<h
  batches : 1<W
  spacing : B≤span h P
  lower : B≤(W-1)*P
  pos : 0<B

variable {P B h W l u x y r z : Int} {w : Grid}

def endFill (P W l u : Int) := l+((u-l)%P)*span W P

def headGrid (P h W l : Int) : Grid :=
  join (periodic h P l) (periodic W P l) l

def filled (P h W l u : Int) : Grid :=
  join (headGrid P h W l) (plain P (endFill P W l u)) (endFill P W l u)

def replace (P h W l u : Int) (w : Grid) : Grid := join (filled P h W l u) w u

namespace Size
variable (s : Size P B h W)
include s

theorem fill_spacing : B≤span W P := by
  have := s.lower
  have := s.positive
  unfold span
  rw [Int.sub_mul,Int.one_mul] at *
  omega

theorem head_ok (l : Int) : Valid P B (headGrid P h W l) := by
  have p := s.positive
  have t := s.batches
  have a := periodic_ok p s.long s.spacing l
  have b := periodic_ok p t s.fill_spacing l
  refine splice a b ?_ ?_ ?_
  · rw [periodic_at p s.long rfl]
  · rw [periodic_at p t rfl]
  · intro x y lt ge _ ey
    have lo := periodic_first_extended p t ge ey
    have hi := (a.bounds x).1
    have := s.lower
    omega

theorem end_ge (l u : Int) : l≤endFill P W l u := by
  have h := Int.emod_nonneg (u-l) (Int.ne_of_gt s.positive)
  have := Int.mul_nonneg h (Int.le_of_lt (cycle_pos s.positive s.batches))
  unfold endFill
  omega

omit s in
theorem end_eq (P W l u : Int) : (endFill P W l u)%P=u%P := by
  let t := (u-l)%P
  have e : endFill P W l u=l+t+t*W*P := by
    change l+t*(W*P+1)=_
    grind
  rw [e,Int.add_mul_emod_self_right]
  have cyc : t%P=(u-l)%P := Int.emod_emod _ _
  rw [congr_add rfl cyc,show l+(u-l)=u by omega]

theorem end_small (width : P*span W P+B ≤ u-l) : endFill P W l u+B≤u := by
  have below := Int.emod_lt_of_pos (u-l) s.positive
  have := Int.mul_le_mul_of_nonneg_right (Int.le_of_lt below)
    (Int.le_of_lt (cycle_pos s.positive s.batches))
  unfold endFill
  omega

theorem filled_ok (l u : Int) : Valid P B (filled P h W l u) := by
  let y := endFill P W l u
  have eq : y%span W P=l%span W P := Int.add_mul_emod_self_right _ _ _
  have phase : (headGrid P h W l y).start=y := by
    unfold headGrid
    rw [join_right (s.end_ge _ _),periodic_at s.positive s.batches eq]
  refine splice (s.head_ok l) (plain_ok s.positive y B) phase ?_ ?_
  · simp [plain,first_at s.positive rfl]
  · intro x y _ _ _ extra
    simp [plain] at extra

theorem replace_ok (width : P*span W P+B ≤ u-l)
    (old : Valid P B w) (boundary : (w u).start=u) :
    Valid P B (replace P h W l u w) := by
  have cap := s.end_small width
  have gap := s.pos
  have done : (filled P h W l u u).start=u := by
    unfold filled
    rw [join_right (show endFill P W l u≤u by omega)]
    exact first_at s.positive (end_eq P W l u).symm
  refine splice (s.filled_ok l u) old done boundary ?_
  intro x y _ ge hx _
  have low : x<endFill P W l u := by
    by_cases small : x<endFill P W l u
    · exact small
    unfold filled at hx
    rw [join_right (show endFill P W l u≤x by omega)] at hx
    exact False.elim (by simp [plain] at hx)
  have start := ((s.filled_ok l u).bounds x).1
  have finish : u≤(w y).start := by
    by_cases eq : u=y
    · subst y;omega
    have := old.before (show u<y by omega)
    omega
  omega

theorem anchored (lt : x<l) (le : l≤u) :
    replace P h W l u w x=periodic h P l x := by
  have := s.end_ge l u
  unfold replace filled headGrid
  rw [join_left (show x<u by omega),join_left (show x<endFill P W l u by omega),
      join_left lt]

end Size


/-- In the application delay = 5H and lead = b₀/3. -/
structure Program (P B : Int) where
  h : Int
  W : Int
  delay : Int
  lead : Int
  size : Size P B h W
  room : P*span W P+B+P+delay ≤ lead

namespace Program
variable (a : Program P B)
def S := span a.h P

def reset (z : Int) (w : Grid) : Grid :=
  replace P a.h a.W (z-a.lead) (w (z-a.delay)).start w

theorem margin (old : Valid P B w) :
    P*span a.W P+B ≤ (w (z-a.delay)).start-(z-a.lead) := by
  have := old.bounds (z-a.delay)
  have := a.room
  omega

theorem before (old : Valid P B w) :
    z-a.lead≤(w (z-a.delay)).start := by
  have := a.margin (z:=z) old
  have := Int.mul_pos a.size.positive (cycle_pos a.size.positive a.size.batches)
  have := a.size.pos
  omega

theorem reset_ok (old : Valid P B w) (z : Int) : Valid P B (a.reset z w) :=
  a.size.replace_ok (a.margin old) old (congrArg Tile.start (old.start _))

theorem retained (old : Valid P B w) (earlier : z≤x+a.delay) :
    a.reset z w x=w x := by
  have h := (old.bounds (z-a.delay)).1
  exact join_right (by omega)

theorem left (old : Valid P B w) (late : x<z-a.lead) :
    a.reset z w x=periodic a.h P (z-a.lead) x :=
  a.size.anchored late (a.before old)

theorem depends {v : Grid} (marker : w (z-a.delay)=v (z-a.delay)) (same : w x=v x) :
    a.reset z w x=a.reset z v x := by
  unfold reset replace join
  rw [marker,same]

def run (origin : Int) : List Int → Grid
  | [] => periodic a.h P origin
  | z :: tail => a.reset z (run origin tail)

theorem run_ok (origin : Int) (signals : List Int) : Valid P B (a.run origin signals) := by
  induction signals with
  | nil => exact periodic_ok a.size.positive a.size.long a.size.spacing origin
  | cons z zs ih => exact a.reset_ok ih z

end Program
end GSH.Mix.Tiles
