module

public import GSH.High.Tracks

@[expose] public section

/-!
A single path chosen by the recursion with the actual origin.
For the application of the trial lemma the admissible bands include
the entire range of initial references of every agreeing A arm.
-/
set_option autoImplicit false
namespace GSH.High
open GSH.Avoider GSH.Scan GSH.Mix.Keys GSH.Mix.Runs GSH.Mix.Period
open GSH.Mix

variable {A M V : Type} {n k i j : Nat} {τ u v x y a t r : Int} {p q : Tier}
    {s z : Step} {F : Frame n τ k} {Z : Markers A F} {f h : Line A} {w : Path}

theorem cap_range (g : Strong a τ p q) (t : Int) :
    q.B≤cap q t ∧ cap q t<q.B+q.L := by
  rcases g with ⟨⟨_,_,_,_,_,_⟩,_,_,_,_,_,_,_,_,_,_,_,_⟩
  have h := Int.emod_lt_of_pos t (show 0<q.L by omega)
  have l := Int.emod_nonneg t (show q.L≠0 by omega)
  unfold cap
  omega

theorem Frame.level (F : Frame n τ k) (b : i≤n) :
    0≤(F.lev i).M ∧ 0<(F.lev i).L ∧
    1000*((F.lev i).M+1)<F.N ∧ 1000*(F.lev i).W<F.N := by
  have := F.large
  have := F.grow b (Nat.le_refl _)
  rcases F.general b with ⟨_,_,_,_,_,_⟩
  rcases F.general (Nat.le_refl n) with ⟨_,_,_,_,_,_⟩
  omega

theorem Frame.positive (F : Frame n τ k) : 0<F.N := by
  have := F.level (Nat.le_refl _)
  omega

theorem Frame.cut_in {s : Family n} (F : Frame n τ k) (b : F.band s x) :
    0≤x ∧ x<F.N ∧ (F.lev s.h.val).M < x := by
  have l := s.h.isLt
  have := F.level (i:=s.h.val+1) (by omega)
  have := F.band_width b
  rcases F.strong l with ⟨⟨_,_,_,_,_,_⟩,_,_,_,_,_,_,_,_,_,_,_,_⟩
  unfold Frame.band at b
  dsimp only at b
  split at b <;> omega

theorem Frame.sep (F : Frame n τ k) (Z : Markers A F) (f : Line A) (b : i<n) :
    Moving.Spaced ((Z i).future f) (F.lev (i+1)).rho := by
  apply (Z i).spacing
  rcases F.strong b with ⟨⟨_,_,_,_,_,_⟩,_,_,_,_,_,_,_,_,_,_,_,_⟩
  omega

def zone (Z : Markers A F) (f : Line A) (t : Int) (i : Nat) (b : i<n) : Band where
  mark := (Z i).future f
  low := (F.lev (i+1)).C-F.a
  high := (F.lev (i+1)).C+(F.lev i).M+F.a
  rad := (F.lev (i+1)).rho
  cap := cap (F.lev (i+1)) t
  nonempty := by
    rcases F.general (i:=i) (by omega) with ⟨_,_,_,_,_,_⟩
    omega
  width := by
    rcases F.strong b with ⟨⟨_,_,_,_,_,_⟩,_,_,_,_,_,_,_,_,_,_,_,_⟩
    omega
  room := by
    have := cap_range (F.strong b) t
    rcases F.strong b with ⟨⟨_,_,_,_,_,_⟩,_,_,_,_,_,_,_,_,_,_,_,_⟩
    omega
  sep := by
    intro x y a c d e g h
    have r := F.sep Z f b
    rcases F.strong b with ⟨⟨_,_,_,_,_,_⟩,_,_,_,_,_,_,_,_,_,_,_,_⟩
    apply r x y g h <;> omega

def dummy : Band :=
  ⟨fun _ => False,0,0,1,2,by decide,by decide,by decide,
    fun _ _ _ _ _ _ bad _ => bad.elim⟩

def process (Z : Markers A F) (f : Line A) (t : Int) : Process where
  band := fun i => if d : i<n then zone Z f t i d else dummy
  next := fun i x => x+(F.lev (i+1)).C

theorem band_at (Z : Markers A F) (f : Line A) (t : Int) (b : i<n) :
    (process Z f t).band i = zone Z f t i b := dite_eq_left b


theorem get_read (B : Band) (d : B.Reads x s) :
    Moving.Reads B.mark B.cap B.cap B.rad x (reading s) := by
  let h := d.first
  refine ⟨⟨h.lower,h.upper,h.real,fun i m l => h.least i l m⟩,?_,?_,?_⟩
  · change s.bit=true → B.mark s.rep ∧ x-B.rad≤s.rep ∧ s.rep<x
    intro e
    have h := d.rep_near e
    have b := (d.near _ h).2
    exact ⟨h.2.2,h.1,of_decide_eq_true (b.symm.trans e)⟩
  · intro e z hz lo
    change s.bit=false at e
    by_cases eq : x≤z
    · exact eq
    have high : z≤x+B.rad := by omega
    have ne := (d.near _ ⟨lo,high,hz⟩).2
    rw [e,decide_eq_true (show z<x by omega)] at ne
    contradiction
  · intro e
    change s.bit=false at e
    simp only [reading,d.nonpast e]
    have := h.upper
    split <;> omega

theorem reading_inj (e : reading s=reading z) : s=z := by
  cases s;cases z
  simp [reading] at e
  simp [e]

theorem agrees_read (Z : Markers A F) (f : Line A) (t : Int) (b : i<n)
    (ref : (zone Z f t i b).Ref x)
    (d : Moving.Reads ((Z i).future f) (cap (F.lev (i+1)) t)
      (cap (F.lev (i+1)) t) (F.lev (i+1)).rho x (reading s)) :
    (zone Z f t i b).Reads x s := by
  obtain ⟨v,rd⟩ := Band.reads_exists ref
  have h : Moving.Near (F.lev (i+1)).rho x x := by
    rcases F.strong b with ⟨⟨_,_,_,_,_,_⟩,_,_,_,_,_,_,_,_,_,_,_,_⟩
    unfold Moving.Near
    omega
  have eq := reading_inj (d.unique (get_read _ rd) (F.sep Z f b) h)
  rwa [eq]

theorem reference (Z : Markers A F) (f : Line A) (t : Int) (b : i<n)
    (lo : -F.a≤x) (hi : x≤(F.lev i).M+F.a) :
    (zone Z f t i b).Ref (x+(F.lev (i+1)).C) := by
  simp only [Band.Ref,zone]
  omega

theorem Track.valid (u : Track Z f t w) : (process Z f t).Valid w 0 n := by
  intro i _ b
  have := u.bounds i (by omega)
  have := F.ap
  rw [band_at _ _ _ b]
  exact agrees_read Z f t b (reference Z f t b (by omega) (by omega)) (u.step _ b)



theorem read_bounds {m : Int → Prop} (pr : 0≤r) (b : Moving.Reads m u u r x (reading s)) :
    x-r≤s.rep ∧ s.rep≤s.raw ∧ x≤s.raw ∧ s.raw≤u ∧
    (s.bit=false → s.rep=s.raw) ∧ (s.bit=true → s.rep<x) := by
  have lo : x≤s.raw := b.first.lo
  have hi : s.raw≤u := b.first.hi
  cases e : s.bit with
  | true =>
    obtain ⟨_,l,h⟩ := b.backHit e
    simp only [reading] at l h
    exact ⟨l,by omega,lo,hi,by simp,fun _ => h⟩
  | false =>
    have eq := b.repEq e
    simp only [reading] at eq
    have v : s.rep=s.raw := by omega
    refine ⟨?_,by omega,lo,hi,fun _ => v,by simp⟩
    omega


theorem Frame.radpos (F : Frame n τ k) (b : i<n) : 0≤(F.lev (i+1)).rho := by
  rcases F.strong b with ⟨⟨_,_,_,_,_,_⟩,_,_,_,_,_,_,_,_,_,_,_,_⟩
  omega

theorem has_track (Z : Markers A F) (f : Line A) (t : Int) :
    ∃ w, Track Z f t w := by
  classical
  let c : Nat → Step → Step :=
    fun i s =>
      if b : i<n then
        if h : (zone Z f t i b).Ref (s.raw+(F.lev (i+1)).C) then
          (Band.reads_exists h).choose
        else ⟨0,0,false⟩
      else ⟨0,0,false⟩
  let w : Path := Nat.rec ⟨0,0,false⟩ c
  have vw (i : Nat) (b : i<n) (l : 0≤(w i).raw) (r : (w i).raw≤(F.lev i).M) :
      (zone Z f t i b).Reads ((w i).raw+(F.lev (i+1)).C) (w (i+1)) := by
    have := F.ap
    have v := reference (x:=(w i).raw) Z f t b (by omega) (by omega)
    change (zone Z f t i b).Reads _ (c i (w i))
    unfold c
    rw [dite_eq_left b,dite_eq_left v]
    exact (Band.reads_exists v).choose_spec
  have inv (i : Nat) (b : i≤n) : 0≤(w i).rep ∧ (w i).rep≤(w i).raw ∧ (w i).raw≤(F.lev i).M := by
    induction i with
    | zero =>
      change 0≤(0:Int) ∧ (0:Int)≤0 ∧ 0≤(F.lev 0).M
      have := F.init
      omega
    | succ i ih =>
      have u := ih (by omega)
      have bounds := read_bounds (F.radpos (i:=i) (by omega))
        (get_read _ (vw i (by omega) (by omega) u.2.2))
      simp only [zone] at bounds
      have v : i<n := by omega
      have := cap_range (F.strong v) t
      rcases F.strong v with ⟨⟨_,_,_,_,_,_⟩,_,_,_,_,_,_,_,_,_,_,_,_⟩
      show 0≤(w (i+1)).rep ∧ (w (i+1)).rep≤(w (i+1)).raw ∧ (w (i+1)).raw≤(F.lev (i+1)).M
      omega
  refine ⟨w,rfl,inv,?_⟩
  intro i b
  have := inv i (by omega)
  exact get_read _ (vw i b (by omega) (by omega))

noncomputable def track (Z : Markers A F) (f : Line A) (t : Int) : Path :=
  (has_track Z f t).choose

theorem spec (Z : Markers A F) (f : Line A) (t : Int) : Track Z f t (track Z f t) :=
  (has_track Z f t).choose_spec



theorem Track.step_bounds (d : Track Z f t w) (b : i<n) :
    let q := (F.lev (i+1))
    (F.lev i).M<(w (i+1)).rep ∧ (w (i+1)).rep≤(w (i+1)).raw ∧
    (w i).raw+q.C-q.rho≤(w (i+1)).rep ∧
    (w i).raw+q.C≤(w (i+1)).raw ∧
    (w (i+1)).raw<q.B+q.L ∧ (w (i+1)).raw+61*q.d≤q.M ∧
    ((w (i+1)).bit=false → (w (i+1)).rep=(w (i+1)).raw) ∧
    ((w (i+1)).bit=true → (w (i+1)).rep<(w i).raw+q.C) := by
  have h := read_bounds (F.radpos b) (d.step i b)
  have := d.bounds i (by omega)
  have := cap_range (F.strong b) t
  rcases F.strong b with ⟨⟨_,_,_,_,_,_⟩,_,_,_,_,_,_,_,_,_,_,_,_⟩
  dsimp only
  exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,h.2.2.2.2⟩

end GSH.High
