module

public import GSH.Panes.Base
public import GSH.Counter.Install

@[expose] public section

/-! Integer signs, reserve budget, and the associated predicates. -/
set_option autoImplicit false
namespace GSH.Panes
noncomputable section
open Classical Pack LowPulse Compare
variable {D E G T : Type} {d f : D} {e h : E} {g k : G} {i j : T}
namespace Frame
variable (p : Frame D E G T) {x y z : Compare.Word D E G T}
    {s : Slot D E G T} {u v w n m : Int}

open Counter

theorem signedL (l : p.book.L i x) : p.cells.range x :=
  fun s => (p.book.rule i s).lb (l s)
theorem signedR (w : p.book.Q i y) : p.cells.range y :=
  fun s => (p.book.rule i s).rb (w s)
theorem boundL (l : p.book.L i x) : Signed p.J (p.enc x) := p.cells.signed (p.signedL l)
theorem boundR (w : p.book.Q i y) : Signed p.J (p.enc y) := p.cells.signed (p.signedR w)

theorem highL (l : p.book.L i x) (v : p.book.tag i=.inr g) :
    Digit p.J (p.enc x) := p.cells.valid fun s => ⟨l.nonneg v s,(p.signedL l s).2⟩

theorem highR (w : p.book.Q i y) (v : p.book.tag i=.inr g) :
    Digit p.J (p.enc y) := p.cells.valid fun s => ⟨w.nonneg v s,(p.signedR w s).2⟩

theorem ok (l : p.book.L i x) (w : p.book.Q i y) : p.book.ok (valSum x y) :=
  fun s => (p.book.rule i s).good (l s) (w s)

theorem bound (l : p.book.L i x) (w : p.book.Q i y) :
    Digit p.J (p.enc x+p.enc y) := by
  rw [←p.cells.add]
  exact p.cells.valid (p.ok l w)

theorem dec_sum (l : p.book.L i x) (w : p.book.Q i y) :
    p.dec (p.enc x+p.enc y)=valSum x y := by
  rw [←p.cells.add]
  exact p.cells.read (p.ok l w)

theorem zero : p.enc (fun _ => 0)=0 := by
  exact p.cells.endpoints false

theorem zeros : p.dec 0=(fun _ => 0) := by
  conv => lhs;rw [←p.zero]
  exact p.cells.read fun i => ⟨Int.le_refl _,p.cells.pos i⟩

theorem edge {z : Compare.Word D E G T} (ok : p.book.ok z) :
    p.enc z=p.J-1 ↔ roof p.book z := by
  rw [show p.enc z=p.J-1 ↔ z=p.cells.side true from p.cells.edge ok true]
  constructor
  · rintro rfl s
    rfl
  · intro h
    exact funext h

theorem select (r : Compare.Report D E G) (n : Int) (u : Letter D E G) :
    ∃ c, p.book.Selected u r (p.dec n) c :=
  Book.select (a:=p.book) (p.cells.reading _) _ _

theorem cost (n : Int) : Mix.Small (p.book.costly (p.dec n)) 6 := p.book.cost _

theorem empty : p.book.passes (p.dec 0) 100 := by
  rw [p.zeros];exact Book.passes.zero _

theorem near (l : p.cells.range x) (w : p.cells.range y)
    (h : Close p.J 2 (p.enc x+p.enc y) n) : p.book.near x y (p.dec n) :=
  p.cells.nearby (Int.le_refl _) l w h

def Left (i : T) (c : Card D E G) (r : Compare.Report D E G) (k : Mode) (x : Compare.Word D E G T) :=
  p.book.L i x ∧ p.book.freeL i x ∧ reserved (p.book.tag i) r ∧
    (k=.ordinary → p.book.acceptsL i c r x) ∧ (k≠.ordinary → x=fun _ => 0)

def Right (i : T) (c : Card D E G) (r : Compare.Report D E G) (k : Mode) (y : Compare.Word D E G T) :=
  p.book.Q i y ∧ p.book.freeR i y ∧ reserved (p.book.tag i) r ∧
    (k=.ordinary → p.book.acceptsR i c r y) ∧ (k≠.ordinary → y=fun _ => 0)

end Frame
end
end GSH.Panes

