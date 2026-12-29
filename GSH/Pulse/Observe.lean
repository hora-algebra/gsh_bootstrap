module

public import GSH.High.Choose
public import GSH.Physical.Rows

@[expose] public section

/-!
Additional measurements for a selector beyond the last ordinary
trial. These are separate from the letters of the trial table.
Only one threshold per level is needed.
-/
set_option autoImplicit false
namespace GSH.Pulse
open GSH.High GSH.Scan GSH.Avoider GSH.Mix.Period
open GSH.Stages (listed_pi listed_inj)
open scoped Classical
noncomputable section
variable {A M V C E H D : Type} {n k m i j a : Nat}
    {τ t x y o u r Δ : Int} {F : High.Frame n τ k} {Z : Markers A F}
    {f h : Line A} {w b : Path} {T : Action A M V}


abbrev Flags (n : Nat) := Fin n → Prop

def flags (F : High.Frame n τ k) (t : Int) (w : Path) : Flags n :=
  fun i =>
    let q := F.lev (i.val+1)
    q.B/2 + t%q.L ≤ (w (i.val+1)).raw

def Starts (z : Flags n) (j : Nat) := ∀ i : Fin n, i.val<j → ¬z i

theorem no_flags (s : SmallBefore F w j) (t : Int) : Starts (flags F t w) j := by
  intro i hi
  have := s i.val hi
  rcases F.strong i.isLt with ⟨⟨_,_,_,_,_,_⟩,_,_,_,_,_,_,_,_,_,_,_,_⟩
  have := Int.emod_nonneg t (show (F.lev (i.val+1)).L≠0 by omega)
  simp only [flags]
  omega

theorem flag_on (h : (F.lev (i+1)).B≤(w (i+1)).raw) (t : Int) (hi : i<n) :
    flags F t w ⟨i,hi⟩ := by
  rcases F.strong hi with ⟨⟨_,_,_,_,_,_⟩,_,_,_,_,_,_,_,_,_,_,_,_⟩
  have := Int.emod_lt_of_pos t (show 0<(F.lev (i+1)).L by omega)
  simp only [flags]
  omega

theorem flags_eq (s : SmallBefore F w j) (s' : SmallBefore F b j)
    (caps : EqualCaps F j t u x y)
    (raw : ∀ i, j≤i → i<n → (w (i+1)).raw+(y-x)=(b (i+1)).raw) :
    flags F t w=flags F u b := by
  funext i
  apply propext
  by_cases e : i.val<j
  · exact iff_of_false (no_flags s t i e) (no_flags s' u i e)
  have d := caps i.val (by omega) i.isLt
  have m := raw i.val (by omega) i.isLt
  unfold cap at d
  dsimp only [flags]
  omega

/-- Select one prefix length, possibly the full length. -/
structure Query (M : Type) (n : Nat) where
  stop : Option (Fin n)
  data : High.Vector M n

namespace Query
variable (q : Query M n)

def limit : Nat := (q.stop.map Fin.val).getD n
def exception : Trial.Exception (High.Letters M) n := ⟨q.limit,q.data⟩

def fire (v : High.Vector M n) (z : Flags n) : Prop :=
  (∀ i : Fin n, i.val < q.limit → v i=q.data i) ∧
  (∀ i : Fin n, q.stop=some i → z i)

theorem paid {v : High.Vector M n} {z : Flags n}
    (h : q.fire v z) (s : Starts z j) (le : j≤n) :
    q.exception.hits j v := by
  refine ⟨?_,h.1⟩
  change j≤q.limit
  unfold limit
  cases e : q.stop with
  | none => exact le
  | some i =>
    change j≤i.val
    exact Nat.le_of_not_gt (fun low => s i low (h.2 i e))

theorem listed (hm : Listed M) (n : Nat) : Listed (Query M n) := by
  have l : Listed (High.Vector M n) :=
    listed_pi (Listed.fin n) (fun _ => hm.prod listBool)
  apply listed_inj ((Listed.fin n).opt.prod l) (fun q => (q.stop,q.data))
  rintro ⟨_,_⟩ ⟨_,_⟩
  simp
end Query

/-- An answer below the minimum cap is independent of the scalar. -/
def Early (F : High.Frame n τ k) (w : Path) (j : Nat) :=
  ∀ i, i<j → (w (i+1)).raw<(F.lev (i+1)).B

theorem early_prefix (p : Track Z f t w) (d : Track Z h u b)
    (s : Early F w j) (le : j≤n) (word : Same 0 (F.lev n).M f h)
    (hi : i≤j) : w i=b i := by
  induction i with
  | zero => exact p.init.trans d.init.symm
  | succ i ih =>
    have g := F.grow (show i+1≤n by omega) (Nat.le_refl _)
    exact step_eq p d (by omega) (fun r a h => word r a (by omega))
      (congrArg Step.raw (ih (by omega))) (.inr (s i hi))

theorem early_data (T : Action A M V) (p : Track Z f t w) (d : Track Z h u b)
    (s : Early F w j) (le : j≤n) (word : Same 0 (F.lev n).M f h)
    (hi : i<j) : edge (block T f) w i=edge (block T h) b i := by
  have ee := fun i h => early_prefix p d s le word (i:=i) h
  have left := p.bounds i (by omega)
  have right := p.bounds (i+1) (by omega)
  have := F.grow (i:=i+1) (show i+1≤n by omega) (Nat.le_refl _)
  unfold edge block
  rw [←ee i (by omega),←ee (i+1) (by omega),
    cut_sub word (i:=(w i).rep) (j:=(w (i+1)).rep) (by omega) (by omega)]

theorem stops (p : Track Z f t w) (d : Track Z h u b)
    (s : Early F w j) (lt : j<n) (word : Same 0 (F.lev n).M f h)
    (far : (F.lev (j+1)).B≤(w (j+1)).raw) :
    (F.lev (j+1)).B≤(b (j+1)).raw := by
  have ee := early_prefix p d s (by omega) word (Nat.le_refl j)
  have g := F.grow (i:=j+1) (by omega) (Nat.le_refl n)
  apply Classical.byContradiction
  intro no
  have eq := step_eq d p lt (fun x l h => (word x l (by omega)).symm)
    (congrArg Step.raw ee.symm) (.inr (by omega))
  rw [eq] at no
  exact no far

def sees (T : Action A M V) (Z : Markers A F) (q : Query M n) (p : Word A) : Prop :=
  (F.lev n).M ≤ p.length ∧
  ∀ f t w, cut f 0 p.length=p → Track Z f t w →
    q.fire (tape (block T f) w n) (flags F t w)

theorem query_supply (T : Action A M V) (p : Track Z f t w) :
    ∃ q : Query M n, ∀ y, (F.lev n).M≤y → sees T Z q (cut f 0 y) := by
  obtain ⟨j,a⟩ := Trial.stop_exists
    (fun i => (F.lev (i+1)).B≤(w (i+1)).raw) (Nat.zero_le n)
  have s : Early F w j := fun i lo => Int.lt_of_not_ge (a.none i (by omega) lo)
  have le : j≤n := a.untilEnd
  let z : Option (Fin n) := if h : j<n then some ⟨j,h⟩ else none
  let q : Query M n := ⟨z,tape (block T f) w n⟩
  have len : q.limit=j := by
    unfold q Query.limit z
    split <;> simp <;> omega
  refine ⟨q,?_⟩
  intro y yy
  have pos := (F.general (Nat.le_refl n)).upper
  have eq : ((cut f 0 y).length:Int)=y := by rw [cut_len];omega
  refine ⟨by omega,?_⟩
  intro h u b same d
  rw [eq] at same
  have word : Same 0 (F.lev n).M f h :=
    fun _ low high => same_of_cut same.symm _ low (by omega)
  constructor
  · intro i low
    rw [len] at low
    exact (early_data T p d s le word low).symm
  intro i mem
  change z=some i at mem
  unfold z at mem
  split at mem
  · next hj =>
    obtain rfl := Option.some.inj mem
    exact flag_on (stops p d s hj word (a.endOrMem.resolve_left (by omega))) u hj
  · contradiction

end
end GSH.Pulse
