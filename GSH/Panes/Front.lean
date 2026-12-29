module

public import GSH.Panes.Join
public import GSH.Ages.Readings

@[expose] public section

/-!
On a low agreement the right can compute the tested initial
segment, including all three kinds of tested places.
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


def expected (p : Frame D E G T) (i : T) (c : Card D E G) (y : Compare.Word D E G T) :
    Compare.Word D E G T
| .base r => c.total r
| .west t => one+y (.west t)
| .home => p.book.adr.book.addr i+y .home
| _ => 0

def initial (p : Frame D E G T) (i : T) (c : Card D E G) (y : Compare.Word D E G T) :=
  p.enc (p.expected i c y)%p.P

theorem initial_read (_J : p.J=a.J) (l : p.Left i c r .ordinary x)
    (w : p.Right i c r .ordinary y) (low : p.book.tag i=.inl (d,e))
    (el : p.enc x=ℓ.l) (er : p.enc y=q.l) (h : n=ℓ.sum a q u)
    (both : Face.Match a .ordinary ℓ q) :
    a.comparison n%p.P=p.initial i c y := by
  unfold initial
  rw [h,both.comp_tot,ite_eq_left rfl,←el,←er,←p.cells.add]
  apply p.pref
  intro s t
  obtain ⟨k,m,_⟩ := l.1.low low
  have v := Book.verified l.1 w.1 (l.2.2.2.1 rfl) (w.2.2.2.1 rfl)
  cases s with
  | base u => exact congrFun v.primary u
  | west i => simp only [valSum,k,expected]
  | home => simp only [valSum,m,expected]
  | east | flip | void => exact t.elim

def pass (p : Frame D E G T) (n u : Int) := p.book.passes (p.dec n) u

theorem pass_eq (e : n%p.P=m%p.P) (u : Int) :
    p.pass n u ↔ p.pass m u := by
  apply forall_congr'
  intro s
  apply forall_congr'
  intro h
  rw [p.pre h e]

def gate (p : Frame D E G T) (a : Scale) (n : Int) := p.pass (a.index n+1) 6

theorem gate_eq {κ : Core a} (J : p.J=a.J) (v : κ.Views p.P n m)
    (low : -a.W<u) (high : u<a.W) :
    p.gate a (n+u) ↔ p.gate a (m+u) :=
  p.pass_eq (v.offset (by rw [←J];exact p.div) low high) _

def test (p : Frame D E G T) (s : Slot D E G T) (n r : Int) :=
  (p.digit s).test (permitted s) n r

theorem test_iff (n r : Int) :
    p.pass n r ↔ ∀ s, checked s → p.test s n r := by
  apply forall_congr'
  intro s
  apply forall_congr'
  intro h
  apply exists_congr
  intro v
  apply and_congr Iff.rfl
  rw [p.digit_formula]
  exact ⟨fun c => metric c.symm,fun c => (tolerance c).symm⟩

def useful (p : Frame D E G T) (a : Scale) (y : Int) :=
  p.pass ((y-10*a.C)/a.step) 100

theorem short (J : p.J=a.J) (y : Int) :
    p.book.passes (p.dec (Face.P a y).l) 100 ↔ p.useful a y := by
  apply p.pass_eq
  change ((y-10*a.C)/a.step%a.J)%p.P=_
  exact Int.emod_emod_of_dvd _ (by rw [←J];exact p.div)
end Frame
end
end GSH.Panes

