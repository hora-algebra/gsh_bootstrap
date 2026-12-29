module

public import GSH.RowBounds.Translate
public import GSH.Ordinary.SectorTransport

@[expose] public section

/-!
The fixed target supplies one word in cut coordinates for the low
levels, and one word in absolute coordinates for the high levels.
-/
set_option autoImplicit false
namespace GSH.RowBounds
open GSH.High GSH.Mix.Keys GSH.Mix.Period GSH.Mix.Runs
open GSH.Scan
variable {n k i m : Nat} {τ a l l' t : Int} {A : Type}
    {f u : Line A} {j s : Family n} {F : Frame n τ k}

def duration (F : Frame n τ k) (j : Family n) (i : Nat) :=
  if i<j.h.val ∧ j.late=true then 2*(F.lev (j.h.val+1)).G else 30*F.N

def template (f u : Line A) (j : Family n) (i : Nat) :=
  if i<j.h.val ∧ j.late=true then u else f

def Models (F : Frame n τ k) (j : Family n) (f u : Line A) :=
  j.late=true → ∀ l, F.band j l →
    Aligned f u l 0 0 (2*(F.lev (j.h.val+1)).G)

theorem model_exists (per : Pure F j f) :
    ∃ u, Models F j f u := by
  by_cases b : j.late=true
  · obtain ⟨q,u,pos,sm,cyc,agree⟩ := per b
    have pq := (F.growth _ j.h.isLt).phase q pos (by omega)
    refine ⟨u,?_⟩
    intro _ l h i lo hi
    simp only [Frame.band,b,↓reduceIte] at h
    have period := cyc.more (Int.dvd_trans (Int.dvd_trans (Int.dvd_mul_right _ τ) pq) h.2.2)
    unfold shift
    rw [Int.zero_add,agree _ (by omega) (by omega),Int.add_comm l,period]
  exact ⟨f,fun q => False.elim (b q)⟩

theorem whole (F : Frame n τ k) (hi : i≤n) :
    0≤(F.lev i).M ∧ 1000*((F.lev i).M+1)<F.N := by
  have x := F.grow hi (Nat.le_refl _)
  have y := F.large
  obtain ⟨_,_,_,_,_,_⟩ := F.general (Nat.le_refl _)
  exact ⟨(F.general hi).upper,by omega⟩

theorem low_room (F : Frame n τ k) (j : Family n) :
    0≤(F.lev j.h.val).M ∧ 100*((F.lev j.h.val).M+1)<(F.lev (j.h.val+1)).G ∧
    (F.lev (j.h.val+1)).G≤(F.lev (j.h.val+1)).M := by
  rcases F.strong j.h.isLt with ⟨⟨_,_,_,_,_,_⟩,_,_,_,_,_,_,_,_,_,_,_,_⟩
  omega

theorem fits (F : Frame n τ k) (j : Family n) (hi : i<n) :
    (F.lev (i+1)).M≤duration F j i ∧ duration F j i≤30*F.N := by
  have h := low_room F j
  have b := whole F (show j.h.val+1≤n from j.h.isLt)
  have c := whole F (show i+1≤n from hi)
  unfold duration
  split
  · next l =>
    have := F.grow (show i+1≤j.h.val from l.1) (Nat.le_of_lt j.h.isLt)
    omega
  · omega

theorem same_words {g : Line A} (matchF : Aligned g f a l 0 (30*F.N))
    (trueBand : F.band j l) (ok : Models F j f u) (hi : i<n) :
    Aligned g (template f u j i) a (backshift j i l) 0 (duration F j i) := by
  have := fits F j hi
  intro x lo upper
  rw [matchF x lo (by omega)]
  unfold template backshift
  split
  · next b =>
    have on := ok b.2 _ trueBand
    unfold duration at upper
    rw [ite_eq_left b] at upper
    exact on _ lo upper
  · rfl

theorem positive (F : Frame n τ k) (hi : i<n) :
    let q := F.lev (i+1)
    0<q.rho ∧ 3*q.rho<q.d ∧ 0<q.R ∧ 0<q.G ∧
      q.C+(F.lev i).M+61*q.d<q.G ∧ q.G<q.W ∧ q.W<q.B ∧
      q.B+q.L+61*q.d<q.M := by
  rcases F.strong hi with ⟨⟨_,_,_,_,_,_⟩,_,_,_,_,_,_,_,_,_,_,_,_⟩
  dsimp only
  omega

theorem cap_bounds (F : Frame n τ k) (hi : i<n) (t : Int) :
    let q := F.lev (i+1)
    q.B≤cap q t ∧ cap q t+61*q.d≤q.M := by
  have b := positive F hi
  have d : 0<(F.lev (i+1)).L := (GSH.Ordinary.Sectors.room F hi).1
  have := Int.emod_nonneg t (Int.ne_of_gt d)
  have := Int.emod_lt_of_pos t d
  dsimp [cap]
  omega

def start (s : Family n) := if s.late then s.h.val+1 else s.h.val

theorem first (s : Family n) : s.h.val≤start s ∧ start s≤s.h.val+1 := by
  unfold start
  split <;> omega

theorem room (h : F.band s a) (lo : start s≤i) (hi : i<n) :
    a≤(F.lev (i+1)).C-(F.lev (i+1)).rho := by
  have := F.prior_width (i:=i) (by omega)
  rcases F.strong hi with ⟨⟨_,_,_,_,_,_⟩,_,_,_,_,_,_,_,_,_,_,_,_⟩
  by_cases eq : i=s.h.val
  · subst i
    by_cases l : s.late=true
    · simp [start,l] at lo; omega
    · simp [Frame.band,l] at h
      omega
  · have := first s
    have b := F.band_width h
    have g := F.grow (show s.h.val+1≤i by omega) (by omega)
    omega

theorem reps {Z : Markers A F} {p : Path} (run : Track Z f t p)
    (h : F.band s a) (lo : start s≤i) (hi : i<n) :
    a≤(p (i+1)).rep := by
  have b := room h lo hi
  have z := positive F hi
  have := run.bounds i (by omega)
  have t := basic (run.step i hi) (by omega)
  simp only [reading] at t
  omega

end GSH.RowBounds
