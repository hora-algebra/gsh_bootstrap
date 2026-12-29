module

public import Std

@[expose] public section

/-!
A finite abstraction of the moving-cut replay in §§4.3–4.6.

The local hypotheses are a separated marker tape, a close radius, the cap
and a common snapped boundary. The global hypotheses are nearby references,
the update rule, and the specified information in an agreement record.
No particular marker algorithm or clock is assumed. The proof derives the
first merger from the true tape, independently of the alternative replay.
-/

set_option autoImplicit false
namespace GSH.Mix.Moving

structure Reading where
  answer : Int
  rep : Int
  back : Bool
deriving DecidableEq, Repr

/-- A capped first hit. A hit exactly at the cap counts as a cap. -/
structure First (w : Int → Prop) (U x m : Int) : Prop where
  lo : x ≤ m
  hi : m ≤ U
  hit : m < U → w m
  least : ∀ z, w z → x ≤ z → m ≤ z

theorem First.bound {w : Int → Prop} {U x m z : Int}
    (a : First w U x m) (b : z = U ∨ w z) (xz : x ≤ z) : m ≤ z := by
  rcases b with b | b
  · exact b ▸ a.hi
  · exact a.least z b xz

theorem First.capOrHit {w : Int → Prop} {U x m : Int}
    (a : First w U x m) : m = U ∨ w m := by
  by_cases e : m = U
  · exact Or.inl e
  · exact Or.inr (a.hit (by have := a.hi; omega))

theorem First.mono {w : Int → Prop} {U x m y n : Int}
    (a : First w U x m) (b : First w U y n) (xy : x ≤ y) : m ≤ n :=
  a.bound b.capOrHit (Int.le_trans xy b.lo)

theorem First.unique {w : Int → Prop} {U x m n : Int}
    (a : First w U x m) (b : First w U x n) : m = n :=
  Int.le_antisymm (a.mono b (Int.le_refl x)) (b.mono a (Int.le_refl x))

theorem First.eq_iff {w : Int → Prop} {U x m y n : Int}
    (a : First w U x m) (b : First w U y n) (xy : x ≤ y) :
    m = n ↔ ∀ z, w z → x ≤ z → y ≤ z := by
  constructor
  · intro e z hz xz
    have h := a.least z hz xz
    have := b.lo
    omega
  · intro hn
    apply Int.le_antisymm (a.mono b xy)
    apply b.bound a.capOrHit
    rcases a.capOrHit with e | h
    · have := b.lo
      have := b.hi
      omega
    · exact hn m h a.lo

def Spaced (w : Int → Prop) (ρ : Int) : Prop :=
  ∀ a b, w a → w b → a - b < 3 * ρ → b - a < 3 * ρ → a = b

def Near (ρ x y : Int) : Prop := x - y < ρ ∧ y - x < ρ

theorem Near.symm {ρ x y : Int} (e : Near ρ x y) : Near ρ y x := ⟨e.2,e.1⟩

/-- A close hit at or to the right of the reference already gives the raw
answer. All changes to the representative occur at a backward hit or a cap. -/
structure Reads (w : Int → Prop) (U snap ρ x : Int) (a : Reading) : Prop where
  first : First w U x a.answer
  backHit : a.back = true → w a.rep ∧ x - ρ ≤ a.rep ∧ a.rep < x
  noBack : a.back = false → ∀ z, w z → x - ρ ≤ z → x ≤ z
  repEq : a.back = false → a.rep = if a.answer < U then a.answer else snap

variable {w : Int → Prop} {U snap ρ x y : Int} {a b : Reading}

theorem Reads.findBack (u : Reads w U snap ρ x a) (sp : Spaced w ρ)
    (z : Int) (hz : w z) (lo : x - ρ ≤ z) (hi : z < x) :
    a.back = true ∧ a.rep = z := by
  cases e : a.back with
  | false =>
    have := u.noBack e z hz lo
    omega
  | true =>
    obtain ⟨hit,hr,hx⟩ := u.backHit e
    exact ⟨rfl,sp _ _ hit hz (by omega) (by omega)⟩

theorem Reads.ordered (u : Reads w U snap ρ x a) (v : Reads w U snap ρ y b)
    (sp : Spaced w ρ) (ne : Near ρ x y) (lt : a.answer < b.answer) :
    a.rep = b.rep ∧ a.back = false ∧ b.back = true ∧
    a.rep = a.answer ∧ w a.rep ∧ First w U (a.rep+1) b.answer := by
  have ax := u.first.lo
  have bu := v.first.hi
  have au : a.answer < U := by omega
  have ha := u.first.hit au
  have ay : a.answer < y := by
    apply Int.lt_of_not_ge
    intro hn
    have := v.first.least _ ha (by omega)
    omega
  obtain ⟨b1,br⟩ := v.findBack sp _ ha (by have := ne.2; omega) ay
  have a0 : a.back = false := by
    cases e : a.back with
    | false => rfl
    | true =>
      obtain ⟨hit,hr,hx⟩ := u.backHit e
      have := ne.2
      have := sp _ _ hit ha (by omega) (by omega)
      omega
  have ar : a.rep = a.answer := by simpa [au] using u.repEq a0
  refine ⟨ar.trans br.symm,a0,b1,ar,ar.symm ▸ ha,?_⟩
  refine ⟨by omega,bu,v.first.hit,?_⟩
  intro z hz az
  apply v.first.least z hz
  by_cases e : y ≤ z
  · exact e
  · have := ne.2
    have := sp _ _ hz ha (by omega) (by omega)
    omega


theorem Reads.flip (u : Reads w U snap ρ x a) (v : Reads w U snap ρ y b)
    (sp : Spaced w ρ) (ne : Near ρ x y) (diff : a.answer ≠ b.answer) :
    a.rep = b.rep ∧ a.back ≠ b.back := by
  by_cases lt : a.answer < b.answer
  · obtain ⟨eq,ha,hb,_⟩ := u.ordered v sp ne lt
    exact ⟨eq,by simp [ha,hb]⟩
  · obtain ⟨eq,hb,ha,_⟩ := v.ordered u sp ne.symm (by omega)
    exact ⟨eq.symm,by simp [ha,hb]⟩

theorem Reads.eq_of_back (u : Reads w U snap ρ x a) (v : Reads w U snap ρ y b)
    (sp : Spaced w ρ) (ne : Near ρ x y) (eb : a.back = b.back) : a = b := by
  have em : a.answer = b.answer := by
    by_cases e : a.answer = b.answer
    · exact e
    · exact absurd eb (u.flip v sp ne e).2
  have er : a.rep = b.rep := by
    cases e : a.back with
    | false =>
      have e' : b.back = false := eb ▸ e
      rw [u.repEq e, v.repEq e', em]
    | true =>
      have e' : b.back = true := eb ▸ e
      obtain ⟨ha,la,ua⟩ := u.backHit e
      obtain ⟨hb,lb,ub⟩ := v.backHit e'
      obtain ⟨_,_⟩ := ne
      exact sp _ _ ha hb (by omega) (by omega)
  cases a; cases b
  simp_all

theorem Reads.unique (u : Reads w U snap ρ x a) (v : Reads w U snap ρ x b)
    (sp : Spaced w ρ) (ne : Near ρ x x) : a = b := by
  apply u.eq_of_back v sp ne
  cases e : a.back with
  | false =>
    cases f : b.back with
    | false => rfl
    | true =>
      obtain ⟨hb,lb,ub⟩ := v.backHit f
      have := u.noBack e _ hb lb
      omega
  | true =>
    obtain ⟨ha,la,ua⟩ := u.backHit e
    exact (v.findBack sp _ ha la ua).1.symm

/-- From a marked representative, predict absence of a separating mark at
the next level. The definition uses the true reading only. -/
def Coalesces (w w' : Int → Prop) (U r C : Int) : Prop :=
  ∀ t, First w U (r+1) t → ∀ z, w' z → r+C ≤ z → t+C ≤ z

theorem Reads.mergeOfLt {w' : Int → Prop} {C U' m n : Int}
    (u : Reads w U snap ρ x a) (v : Reads w U snap ρ y b)
    (sp : Spaced w ρ) (ne : Near ρ x y) (lt : a.answer < b.answer)
    (f : First w' U' (a.answer+C) m) (g : First w' U' (b.answer+C) n) :
    Coalesces w w' U a.rep C ↔ m = n := by
  obtain ⟨_,_,_,ar,_,trueNext⟩ := u.ordered v sp ne lt
  rw [f.eq_iff g (by omega)]
  constructor
  · intro h
    have e := h _ trueNext
    rw [ar] at e
    exact e
  · intro h t ft
    have e := ft.unique trueNext
    rw [ar, e]
    exact h

theorem Reads.merge {w' : Int → Prop} {C U' m n : Int}
    (u : Reads w U snap ρ x a) (v : Reads w U snap ρ y b)
    (sp : Spaced w ρ) (ne : Near ρ x y) (diff : a.answer ≠ b.answer)
    (f : First w' U' (a.answer+C) m) (g : First w' U' (b.answer+C) n) :
    Coalesces w w' U a.rep C ↔ m = n := by
  by_cases lt : a.answer < b.answer
  · exact u.mergeOfLt v sp ne lt f g
  · rw [(u.flip v sp ne diff).1, eq_comm (a := m)]
    exact v.mergeOfLt u sp ne.symm (by omega) g f

structure Tape where
  marks : Nat → Int → Prop
  cap : Nat → Int
  snap : Nat → Int
  radius : Nat → Int
  jump : Nat → Int
  spaced : ∀ i, Spaced (marks i) (radius i)

structure Path where
  atLevel : Nat → Reading
  ref : Nat → Int

def Meets (t : Tape) (u : Path) (n i : Nat) : Prop :=
  n ≤ i ∨ Coalesces (t.marks i) (t.marks (i+1)) (t.cap i)
                  (u.atLevel i).rep (t.jump (i+1))

structure PathOn (t : Tape) (h n : Nat) (u : Path) : Prop where
  read : ∀ i, h ≤ i → i ≤ n →
      Reads (t.marks i) (t.cap i) (t.snap i) (t.radius i) (u.ref i) (u.atLevel i)
  next : ∀ i, h ≤ i → i < n →
      u.ref (i+1) = (u.atLevel i).answer + t.jump (i+1)

structure Joint (t : Tape) (h n : Nat) (u v : Path) : Prop where
  lo : h ≤ n
  left : PathOn t h n u
  right : PathOn t h n v
  near : ∀ i, h ≤ i → i ≤ n → Near (t.radius i) (u.ref i) (v.ref i)
  last : u.atLevel (n+1) = v.atLevel (n+1)

variable {t : Tape} {h n k i j : Nat} {u v : Path}
def Split (u v : Path) (i : Nat) := (u.atLevel i).answer ≠ (v.atLevel i).answer

theorem Joint.merges (r : Joint t h n u v) (hi : h ≤ i) (ni : i < n)
    (diff : Split u v i) : Meets t u n i ↔
      (u.atLevel (i+1)).answer = (v.atLevel (i+1)).answer := by
  have ni' := Nat.le_of_lt ni
  have f := (r.left.read (i+1) (by omega) (by omega)).first
  have g := (r.right.read (i+1) (by omega) (by omega)).first
  rw [r.left.next _ hi ni] at f
  rw [r.right.next _ hi ni] at g
  have e := (r.left.read _ hi ni').merge (r.right.read _ hi ni')
       (t.spaced i) (r.near _ hi ni') diff f g
  simp only [Meets, Nat.not_le.mpr ni, false_or]
  exact e


theorem Joint.switched (r : Joint t h n u v)
    (hi : h ≤ i) (ni : i ≤ n) (diff : Split u v i) :
    (u.atLevel i).rep = (v.atLevel i).rep ∧
    (u.atLevel i).back ≠ (v.atLevel i).back :=
  (r.left.read _ hi ni).flip (r.right.read _ hi ni) (t.spaced i) (r.near _ hi ni) diff

theorem Joint.after (r : Joint t h n u v)
    (hi : h ≤ i) (eq : (u.atLevel i).answer = (v.atLevel i).answer)
    (ij : i < j) (nj : j ≤ n+1) : u.atLevel j = v.atLevel j := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases last : j+1=n+1
    · rw [last]; exact r.last
    have hj : h ≤ j := by omega
    have nj' : j < n := by omega
    have prev : (u.atLevel j).answer = (v.atLevel j).answer := by
      by_cases same : i=j
      · exact same ▸ eq
      · rw [ih (by omega) (by omega)]
    have refs : u.ref (j+1) = v.ref (j+1) := by
      rw [r.left.next _ hj nj', r.right.next _ hj nj', prev]
    have b' := r.right.read (j+1) (by omega) (by omega)
    have n' := r.near (j+1) (by omega) (by omega)
    rw [←refs] at b' n'
    exact (r.left.read (j+1) (by omega) (by omega)).unique b' (t.spaced _) n'

structure Earliest (P : Nat → Prop) (h n k : Nat) : Prop where
  lo : h ≤ k
  hi : k ≤ n
  yes : P k
  no : ∀ i, h ≤ i → i < k → ¬ P i

theorem firstAmong {P : Nat → Prop} (lo : h ≤ n) (e : P n) :
    ∃ k, Earliest P h n k := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases earlier : ∃ j, h ≤ j ∧ j < n ∧ P j
    · obtain ⟨j, hj, jn, pj⟩ := earlier
      obtain ⟨k, hk⟩ := ih j jn hj pj
      exact ⟨k,hk.lo,Nat.le_trans hk.hi (Nat.le_of_lt jn),hk.yes,hk.no⟩
    · exact ⟨n,lo,Nat.le_refl _,e,fun i hi hn pi => earlier ⟨i,hi,hn,pi⟩⟩

theorem earliest_merge (t : Tape) (u : Path) (hn : h ≤ n) :
    ∃ k, Earliest (Meets t u n) h n k :=
  firstAmong hn (Or.inl (Nat.le_refl n))

theorem Joint.split_through (r : Joint t h n u v)
    (e : Earliest (Meets t u n) h n k)
    (d : Split u v h) (hi : h ≤ i) (ik : i ≤ k) : Split u v i := by
  induction i with
  | zero =>
    have z : h = 0 := by omega
    exact z ▸ d
  | succ i ih =>
    by_cases same : h=i+1
    · exact same ▸ d
    have hi' : h ≤ i := by omega
    have ni' : i < n := by have := e.hi; omega
    have di := ih hi' (by omega)
    exact fun eq => e.no _ hi' (by omega) ((r.merges hi' ni' di).mpr eq)

theorem Joint.steady (r : Joint t h n u v)
    (e : Earliest (Meets t u n) h n k)
    (d : Split u v h) (ki : k+1 < i) (ni : i ≤ n+1) : u.atLevel i = v.atLevel i := by
  have dk := r.split_through e d e.lo (Nat.le_refl _)
  have co := (r.merges e.lo (by omega) dk).mp e.yes
  exact r.after (by have := e.lo; omega) co ki ni


/- No algebraic assumptions on the ordered products are needed. -/
variable {A : Type} {prod : Int → Int → A} {orig edit : Nat → A × Bool}

def Tail (prod : Int → Int → A) (u : Path) (i : Nat) : A × Bool :=
  (prod (u.atLevel i).rep (u.atLevel (i+1)).rep,
   Bool.xor (u.atLevel i).back (u.atLevel (i+1)).back)

/-- A replay has an arbitrary product entry at its first level h. -/
structure Replay (prod : Int → Int → A) (h n : Nat) (u v : Path)
    (orig edit : Nat → A × Bool) : Prop where
  earlier : ∀ i, i < h → orig i = edit i
  bit : ∃ z, (orig h).2 = Bool.xor z (u.atLevel h).back ∧
             (edit h).2 = Bool.xor z (v.atLevel h).back
  suffix : ∀ i, h ≤ i → i ≤ n →
    orig (i+1) = Tail prod u i ∧ edit (i+1) = Tail prod v i

theorem xor_flipped {a b c d : Bool} (ab : a ≠ b) (cd : c ≠ d) :
    Bool.xor a c = Bool.xor b d := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all

theorem Replay.at_boundary (o : Replay prod h n u v orig edit)
    (r : Joint t h n u v) (eq : orig h = edit h) : u.atLevel h = v.atLevel h := by
  obtain ⟨z, ob, eb⟩ := o.bit
  apply (r.left.read h (Nat.le_refl h) r.lo).eq_of_back
    (r.right.read h (Nat.le_refl h) r.lo) (t.spaced h)
    (r.near h (Nat.le_refl h) r.lo)
  apply (Bool.xor_right_inj (x := z)).mp
  rw [←ob, ←eb, eq]

theorem Replay.beyond (o : Replay prod h n u v orig edit)
    (hj : h ≤ j) (nj : j ≤ n)
    (e : u.atLevel j = v.atLevel j) (e' : u.atLevel (j+1) = v.atLevel (j+1)) :
    orig (j+1) = edit (j+1) := by
  obtain ⟨ov, ev⟩ := o.suffix j hj nj
  rw [ov, ev, Tail, Tail, e, e']

theorem Replay.unchanged (o : Replay prod h n u v orig edit)
    (r : Joint t h n u v) (eq : orig h = edit h) :
    (∀ j, h ≤ j → j ≤ n+1 → u.atLevel j = v.atLevel j) ∧
    (∀ j, j ≤ n+1 → orig j = edit j) := by
  have e := o.at_boundary r eq
  have same : ∀ j, h ≤ j → j ≤ n+1 → u.atLevel j = v.atLevel j := by
    intro j hj nj
    by_cases jh : j = h
    · exact jh.symm ▸ e
    · exact r.after (Nat.le_refl h) (congrArg Reading.answer e) (by omega) nj
  refine ⟨same, ?_⟩
  intro j nj
  by_cases earlier : j < h
  · exact o.earlier j earlier
  by_cases start : j = h
  · exact start.symm ▸ eq
  cases j with
  | zero => omega
  | succ j =>
    exact o.beyond (by omega) (by omega) (same j (by omega) (by omega))
      (same (j+1) (by omega) nj)

theorem Replay.between (o : Replay prod h n u v orig edit)
    (r : Joint t h n u v) (e : Earliest (Meets t u n) h n k)
    (d : Split u v h) (hj : h ≤ j) (jk : j < k) :
    orig (j+1) = edit (j+1) := by
  have := e.hi
  obtain ⟨ov, ev⟩ := o.suffix j hj (by omega)
  obtain ⟨rep, bit⟩ := r.switched hj (by omega) (r.split_through e d hj (by omega))
  obtain ⟨rep', bit'⟩ := r.switched (i := j+1) (by omega) (by omega)
    (r.split_through e d (by omega) (by omega))
  rw [ov, ev, Tail, Tail, rep, rep', xor_flipped bit bit']

theorem Replay.support (o : Replay prod h n u v orig edit)
    (r : Joint t h n u v) (e : Earliest (Meets t u n) h n k) :
    (∀ i, i ≤ n+1 → orig i ≠ edit i → i = h ∨ i = h+1) ∨
    (∀ i, i ≤ n+1 → orig i ≠ edit i → i = h ∨ i = k+1 ∨ i = k+2) := by
  by_cases d : (u.atLevel h).answer = (v.atLevel h).answer
  · left
    intro i ni diff
    by_cases before : i < h
    · exact absurd (o.earlier _ before) diff
    by_cases inside : i ≤ h+1
    · omega
    cases i with
    | zero => omega
    | succ i =>
      exact absurd (o.beyond (by omega) (by omega)
        (r.after (Nat.le_refl h) d (by omega) (by omega))
        (r.after (Nat.le_refl h) d (by omega) ni)) diff
  · right
    intro i ni diff
    have hk := e.lo
    by_cases before : i < h
    · exact absurd (o.earlier _ before) diff
    by_cases start : i = h
    · exact Or.inl start
    cases i with
    | zero => omega
    | succ i =>
      by_cases middle : i < k
      · exact absurd (o.between r e d (by omega) middle) diff
      by_cases edge : i ≤ k+1
      · omega
      exact absurd (o.beyond (by omega) (by omega)
        (r.steady e d (by omega) (by omega))
        (r.steady e d (by omega) ni)) diff

/-- The merger index works for every replay from level h. In particular a
changed last entry alone is impossible. The first difference is exactly h.
The equality case includes all raw readings, hence all selector comparisons. -/
theorem moving_replay (t : Tape) (u : Path) (hn : h ≤ n) :
  ∃ k, Earliest (Meets t u n) h n k ∧
    ∀ (A : Type) (prod : Int → Int → A) (v : Path) (orig edit : Nat → A × Bool),
    Joint t h n u v → Replay prod h n u v orig edit →
    ((∀ i, i ≤ n+1 → orig i = edit i) ∧
     (∀ i, h ≤ i → i ≤ n+1 → u.atLevel i = v.atLevel i)) ∨
    (orig h ≠ edit h ∧ (∀ i, i < h → orig i = edit i) ∧
     ((∀ i, i ≤ n+1 → orig i ≠ edit i → i = h ∨ i = h+1) ∨
      (∀ i, i ≤ n+1 → orig i ≠ edit i → i = h ∨ i = k+1 ∨ i = k+2))) := by
  obtain ⟨k, e⟩ := earliest_merge t u hn
  refine ⟨k,e,?_⟩
  intro A prod v orig edit r o
  by_cases eq : orig h = edit h
  · exact Or.inl (o.unchanged r eq).symm
  · exact Or.inr ⟨eq,o.earlier,o.support r e⟩

end GSH.Mix.Moving

