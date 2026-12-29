module

public import GSH.Panes.Front

@[expose] public section

/-!
A group can make a nonzero left contribution in a tested slot
only if it is that slot's exceptional group. This formulation
also covers the single-copy slots.
-/
set_option autoImplicit false
namespace GSH.Panes
noncomputable section
open Classical Pack LowPulse Compare
variable {D E G T : Type} {d f : D} {e h : E} {g k : G} {i j : T}
namespace Frame
variable (p : Frame D E G T) {x y z : Compare.Word D E G T}
    {s : Slot D E G T} {u v w n m : Int}
open Counter
variable {c : Card D E G} {r : Compare.Report D E G}
    {b : Mode} {a : Scale} {ℓ q : Face}


def except (p : Frame D E G T) : Slot D E G T → Option G
| .base (_, .bias k) => k
| .west t => group (p.book.tag t)
| _ => none

def allowance (p : Frame D E G T) (s : Slot D E G T) (g : G) :=
  if p.except s=some g then permitted s else fun u => u=0

theorem zero_when (l : p.book.L i x) (d : p.book.tag i=.inr g)
    (hs : checked s) (ne : p.except s≠some g) : x s=0 := by
  cases s with
  | base r =>
    have h := l.initial
    rw [d] at h
    obtain ⟨q,_|_|k⟩ := r
    · exact h (q,.left)
    · exact hs.elim
    · cases k with
      | none => exact hs.elim
      | some k =>
        have ng : g≠k := fun e => ne (by rw [e];rfl)
        have t : (High.pair g (.bias (some k))).L (x (.base (q,.bias (some k)))) :=
          h (q,.bias (some k))
        simp only [High.pair,ng,↓reduceIte] at t
        exact t
  | west j =>
    have diff : i≠j := fun eq => ne (by subst j;rw [except,d];rfl)
    exact ((l.high d).1 j diff).1
  | home => exact (l.high d).2.1
  | east | flip | void => exact hs.elim

theorem allowed (l : p.book.L i x) (d : p.book.tag i=.inr g)
    (hs : checked s) : p.allowance s g (x s) := by
  unfold allowance
  split
  · exact l.admits d s
  · exact p.zero_when l d hs ‹_›

theorem signal (l : p.book.L i x) (d : p.book.tag i=.inr g)
    (high : ℓ.HighL a b) (e : p.enc x=ℓ.l)
    (lo : -a.C≤n) (hi : n≤a.C) :
    p.dec (a.index (ℓ.age a+n)+1)=x := by
  rw [high.signal lo hi,←e]
  exact p.cells.read fun s => ⟨l.nonneg d s,(p.signedL l s).2⟩

def slide (a : Scale) : Mix.Gates.Gate where
  D := a.step
  pos := a.stepPos
  start := 10*a.C
  G x := a.index x+1
  offset n := by
    have h := Face.shift_near a n
    rw [Face.pPos] at h
    exact h

def suspect (p : Frame D E G T) (a : Scale) (n : Int) :=
  p.pass ((slide a).R n) 12

def suspectShift (p : Frame D E G T) (a : Scale) (g : G) (y : Int) :=
  ∀ s, checked s →
    (p.digit s).test (Mix.Gates.Gate.difference (permitted s) (p.allowance s g))
      (y/a.step) 15

theorem ordinary (t : p.gate a n) (lo : -a.step≤m-n) (hi : m-n≤a.step) :
    p.suspect a m := by
  intro s h
  have active := (p.test_iff _ _).mp t s h
  have val := Mix.Gates.Gate.ordinary_reject (slide a) (p.digit s)
    (F:=permitted s) (u:=n) (v:=m) active lo hi
  obtain ⟨v,k,c⟩ := val
  exact ⟨v,k,by rw [p.digit_formula];exact (tolerance c).symm⟩

theorem ordinary_loss (t : p.suspect a n) (lo : -a.step≤m-n) (hi : m-n≤a.step) :
    p.useful a m := by
  apply (p.test_iff _ _).mpr
  intro s h
  obtain ⟨v,k,c⟩ := Mix.Gates.Gate.ordinary_backup (slide a) (p.digit s)
    (F:=permitted s) (v:=n) (y:=m) ((p.test_iff _ _).mp t s h) lo hi
  exact ⟨v,k,c.mono (by decide)⟩


theorem positive (t : p.gate a n)
    (l : p.book.L i x) (d : p.book.tag i=.inr g)
    (high : ℓ.HighL a b) (e : p.enc x=ℓ.l)
    (lo : -a.step≤n-ℓ.age a-u) (hi : n-ℓ.age a-u≤a.step) :
    p.suspectShift a g u := by
  intro s h
  have active := (p.test_iff _ _).mp t s h
  have zero := p.signal l d high e (n:=0)
    (by have := a.cp;omega) (Int.le_of_lt a.cp)
  rw [Int.add_zero] at zero
  have ok : p.allowance s g ((p.digit s).read ((slide a).G (ℓ.age a))) := by
    rw [←p.digit_formula]
    change p.allowance s g (p.dec (a.index (ℓ.age a)+1) s)
    rw [zero]
    exact p.allowed l d h
  exact Mix.Gates.Gate.positive_reject (slide a) (p.digit s)
    (F:=permitted s) (v:=n) (u:=ℓ.age a) (y:=u) active ok lo hi

theorem positive_loss (l : p.book.L i x) (d : p.book.tag i=.inr g)
    (high : ℓ.HighL a b) (e : p.enc x=ℓ.l) (h : ℓ.age a+u=n)
    (lost : p.suspectShift a g u) (c : checked s) (away : p.except s≠some g) :
    p.test s ((slide a).R n) 19 := by
  have zero := p.signal l d high e (n:=0)
    (by have := a.cp;omega) (Int.le_of_lt a.cp)
  rw [Int.add_zero] at zero
  have ok : (p.digit s).read ((slide a).G (ℓ.age a))=0 := by
    rw [←p.digit_formula]
    change p.dec (a.index (ℓ.age a)+1) s=0
    rw [zero]
    exact p.zero_when l d c away
  have v := lost s c
  rw [allowance,ite_eq_right away] at v
  exact Mix.Gates.Gate.positive_backup (slide a) (p.digit s) h ok v

theorem backup (t : ∀ s, checked s → p.test s ((slide a).R n) 19)
    (lo : -a.step≤m-n) (hi : m-n≤a.step) : p.useful a m := by
  apply (p.test_iff _ _).mpr
  intro s h
  obtain ⟨v,k,c⟩ := Mix.Gates.Gate.backup_band (slide a) (p.digit s)
    (F:=permitted s) (v:=n) (y:=m) (t s h) lo hi
  exact ⟨v,k,c.mono (by decide)⟩

end Frame
end
end GSH.Panes

