module

public import GSH.High.Primary

@[expose] public section

/-!
Direct instructions and fallback tables. A mismatched report overrides
the table only at the small set of prescribed centers. A winning first
index handles all changed end products from every compatible replay.
-/
set_option autoImplicit false
namespace GSH.High
open GSH.Avoider GSH.Scan GSH.Mix.Keys GSH.Mix.Runs GSH.Mix.Period
open GSH.Mix

variable {A M V : Type} {n k i j : Nat} {τ u v x y a t r : Int} {p q : Tier}
    {s z : Step} {F : Frame n τ k} {Z : Markers A F} {f h : Line A} {w b : Path}

variable {D : Type} {m : Nat} {T : Action A M V}

def accum (T : Action A M V) (v : Vector M n) : Nat → M
  | 0 => T.unit
  | i+1 => T.mul (accum T v i) (if h : i<n then (v ⟨i,h⟩).1 else T.unit)

def stamp (T : Action A M V) (v : Vector M n) (z : Letters M) :=
  T.mul (accum T v n) z.1

theorem accum_tape (T : Action A M V) (a : Track Z f t w) (b : i≤n) :
    accum T (tape (block T f) w n) i=block T f 0 (w i).rep := by
  induction i with
  | zero =>
    rw [accum,a.init]
    change T.unit=block T f 0 0
    unfold block
    rw [cut_empty (Int.le_refl _),T.nil]
  | succ i ih =>
    have hi : i<n := by omega
    have := a.bounds i (by omega)
    have := a.step_bounds hi
    rw [accum,dite_eq_left hi,ih (by omega)]
    simp only [tape,edge,block]
    rw [cut_add (i:=(w i).rep) (l:=0) (r:=(w (i+1)).rep) (by omega) (by omega),
      T.append]

theorem stamp_exact (T : Action A M V) (a : Track Z f t w)
    (le : (F.lev n).M≤r) :
    stamp T (tape (block T f) w n) (last (block T f) r w n)=block T f 0 r := by
  unfold stamp
  have := a.bounds n (Nat.le_refl _)
  rw [accum_tape T a (Nat.le_refl _)]
  simp only [last,block]
  rw [cut_add (l:=0) (i:=(w n).rep) (r:=r) (by omega) (by omega),T.append]

structure Table (T : Action A M V) (n : Nat) where
  correct : V → V → V
  cancels : ∀ x y, T.plus x (correct x y)=y
  assoc : ∀ x y z, T.mul (T.mul x y) z=T.mul x (T.mul y z)
  label : Vector M n → Command
  beta : Vector M n → Letters M → V

def combine (l r : Claim M V) : Command :=
  ⟨l.want.u,r.want.W,r.want.packet⟩

theorem ignores (l : Claim M V) : combine l l=l.want := rfl

def cancel (T : Action A M V) (c : V → V → V) (n : Nat) (x y : V)
    (v : Vector M n) (z : Letters M) := c (T.act x (stamp T v z)) y

def fallback (T : Action A M V) (b : Table T n) (v : Vector M n) (z : Letters M) :
    Signal M V :=
  ⟨b.label v,stamp T v z,fun m => b.beta v (T.mul z.1 m,z.2)⟩

def forced (T : Action A M V) (b : Table T n) (l r : Claim M V)
    (v : Vector M n) (z : Letters M) : Signal M V :=
  ⟨combine l r,stamp T v z,fun m => b.correct (T.act l.x (T.mul (stamp T v z) m)) r.y⟩

open Classical in
noncomputable def signal (b : Table T n) (R : Report M V D n m)
    (v : Vector M n) (z : Letters M) : Signal M V :=
  match R with
  | none => fallback T b v z
  | some e => if Applies e v then forced T b e.1.2.claim e.2.2.claim v z else fallback T b v z

theorem signal_stamp (b : Table T n) (R : Report M V D n m)
    (v : Vector M n) (z : Letters M) : (signal b R v z).prefixProduct=stamp T v z := by
  cases R with
  | none => rfl
  | some e => simp only [signal];split <;> rfl


theorem direct_of_report (b : Table T n) (R : Report M V D n m)
    {l r : Info n (Primary M V D n m)} (v : Vector M n) (z : Letters M)
    (eq : R=some (l,r)) (ap : Applies (l,r) v) :
    Direct T l.2.claim r.2.claim (signal b R v z) := by
  rw [eq,signal,ite_eq_left ap]
  exact ⟨rfl,fun _ => b.cancels _ _⟩

theorem unused (b : Table T n) (R : Report M V D n m)
    {v : Vector M n} (z : Letters M)
    (un : ¬Prescribed R v) : signal b R v z=fallback T b v z := by
  cases R with
  | none => rfl
  | some e => rw [signal,ite_eq_right (fun h => un ⟨_,rfl,h⟩)]

theorem full_direct (b : Table T n) (c : Claim M V) (v : Vector M n) (z : Letters M)
    (lab : b.label v=c.want)
    (good : ∀ y, b.beta v y=cancel T b.correct n c.x c.y v y) :
    Direct T c c (fallback T b v z) := by
  refine ⟨lab,?_⟩
  intro m
  simp only [fallback,good,cancel,stamp,b.assoc,b.cancels]

def WinsAt (B : Table T n) (R : Report M V D n m)
    (g : Int → Int → M) (P : Process) (w : Path) (c : Claim M V) (j : Nat) :=
  ∀ r b v z, Replay P g r w b j v z →
    signal B R v z=signal B R (tape g w n) (last g r w n) ∨
      Direct T c c (signal B R v z)

def Ready (B : Table T n) (m : Nat) :=
  ∀ {D : Type} (R : Report M V D n m) (g : Int → Int → M) (P : Process)
    (w : Path), P.Valid w 0 n → ∀ c : Claim M V,
      ∃ j, j+4<n ∧ WinsAt B R g P w c j

theorem choose_table (hm : Listed M) (hv : Listed V)
    (T : Action A M V)
    (assoc : ∀ x y z, T.mul (T.mul x y) z=T.mul x (T.mul y z))
    (add : ∀ x y, ∃ z, T.plus x z=y)
    (l : List (M × Bool)) (all : ∀ z, z∈l) :
    ∃ n, 4≤n ∧ ∃ B : Table T n, Ready B l.length := by
  let c := fun x y => (add x y).choose
  have cc : ∀ x y, T.plus x (c x y)=y := fun x y => (add x y).choose_spec
  obtain ⟨n,size,lab,beta,ok⟩ := local_choice hm listCmd hv emptyCmd T.zero
    (2*(l.length*rowLimit l.length)) (cancel T c)
  let B := Table.mk c cc assoc lab beta
  refine ⟨n,size,B,?_⟩
  intro D R g P w h claim
  obtain ⟨ll,bd,cover⟩ := exceptional l all R
  obtain ⟨j,e,_,win⟩ := ok g P w h claim.x claim.y claim.want ll []
    (by simp only [List.length_nil];omega)
  refine ⟨j,e,?_⟩
  intro r b v z re
  rcases win r b v z re with ⟨rfl,rfl,_⟩|⟨no,lg,cr⟩
  · exact .inl rfl
  · have un : ¬Prescribed R v := by
      intro x
      obtain ⟨a,mem,hit⟩ := cover v x j (by omega)
      exact no _ mem hit
    rw [unused _ _ _ un]
    exact .inr (full_direct B claim v z lg cr)
end GSH.High

