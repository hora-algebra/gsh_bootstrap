module

public import GSH.RowBounds.Windows

@[expose] public section

/-!
A witness records a hypothetical origin and arbitrary past. Moving
all its answers to the fixed coordinates preserves the capped rule.
At the target's transition level we replace the entire reference
band by a single reference using only purity.
-/
set_option autoImplicit false
namespace GSH.RowBounds
open GSH.High GSH.Mix.Keys GSH.Mix.Period GSH.Mix.Runs
open GSH.Scan
open GSH.Mix.Moving (Reading Reads Near)
variable {n k i : Nat} {τ a l t : Int} {A : Type}
    {f u : Line A} {j s : Family n} {F : Frame n τ k} {Z : Markers A F}

structure Witness (Z : Markers A F) (j : Family n) (f : Line A) (t : Int) (s : Family n) where
  x : Int
  l : Int
  error : Int
  z : Int
  g : Line A
  p : Path
  src : F.band s x
  tgt : F.band j l
  eMin : -10≤error
  eMax : error≤10
  clock : z=(x+(t-l)+error)%F.N
  run : Track Z g z p
  align : Aligned g f x l 0 (30*F.N)

def change (j : Family n) (i : Nat) : Prop := i=j.h.val ∧ j.late=true
instance (j : Family n) (i : Nat) : Decidable (change j i) :=
  inferInstanceAs (Decidable (i=j.h.val ∧ j.late=true))

theorem steady {j : Family n} (b : ¬change j (i+1)) (l : Int) :
    backshift j i l=backshift j (i+1) l := by
  unfold backshift
  unfold change at b
  by_cases p : j.late=true
  · simp [p] at *
    split <;> split <;> omega
  · simp [p]

namespace Witness
variable (w : Witness Z j f t s)
def δ (i : Nat) := backshift j i w.l-w.x
def bound (i : Nat) := cap (F.lev (i+1)) w.z+w.δ i
def state (i : Nat) := move (reading (w.p (i+1))) (w.δ i)
def ref (i : Nat) := (w.p i).raw+(F.lev (i+1)).C+w.δ i
def canonicalRef (i : Nat) :=
  if change j i then 99*(F.lev (i+1)).G else w.ref i

theorem translated (ok : Models F j f u) (lo : start s≤i) (hi : i<n) :
    Reads ((Z i).future (template f u j i)) (w.bound i) (w.bound i)
      (F.lev (i+1)).rho (w.ref i) (w.state i) := by
  have pos := positive F hi
  have sr := room w.src lo hi
  have x := (F.band_width w.src).1
  have known := w.run.bounds i (by omega)
  have upper := cap_bounds F hi w.z
  have fit := fits F j hi
  exact letters _ (w.run.step i hi) (by omega) (by omega)
    (same_words w.align w.tgt ok hi) (by omega) (by omega)

theorem post (hp : Pure F j f) (ok : Models F j f u) (lo : start s≤i) (hi : i<n) :
    Reads ((Z i).future (template f u j i)) (w.bound i) (w.bound i)
      (F.lev (i+1)).rho (w.canonicalRef i) (w.state i) := by
  have orig := w.translated ok lo hi
  unfold canonicalRef
  split
  · next p =>
    obtain ⟨rfl,h⟩ := p
    let q := F.lev (j.h.val+1)
    have pure : Low (q.d-1) (98*q.G) (q.W+2*q.G) f := hp h
    have y := w.tgt
    simp only [Frame.band,h,↓reduceIte] at y
    have sr := room w.src lo hi
    have x := (F.band_width w.src).1
    have known := w.run.bounds _ (Nat.le_of_lt hi)
    have upper := cap_bounds F hi w.z
    have pos := positive F hi
    rcases F.strong hi with ⟨⟨_,_,_,_,_,_⟩,_,_,_,_,_,_,_,_,_,_,_,_⟩
    apply canonical (l:=98*q.G) (r:=q.W+q.G) orig
    · omega
    · simp [q,ref,δ,backshift]; omega
    · simp [q,ref,δ,backshift]; omega
    · unfold q; omega
    · unfold q; omega
    · simp [q,bound,δ,backshift]; omega
    intro i left right
    simp [template]
    exact unmarked _ pure left (by unfold q at *; omega) (by omega)
  · exact orig

end Witness
end GSH.RowBounds
