module

public import GSH.Panes.Cells

@[expose] public section

/-!
The canonical comparison digits are read from the actual
combined count, including any multiple of the pad period.
They agree with the card exactly in ordinary mode. In
exceptional mode they are all maximal.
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


theorem mismatch (J : p.J=a.J) (l : ℓ.L a) (w : q.R a)
    (lx : p.cells.range x) (wy : p.cells.range y)
    (el : p.enc x=ℓ.l) (er : p.enc y=q.l)
    (h : n=ℓ.sum a q u) : p.book.near x y (p.dec (a.comparison n)) := by
  apply p.near lx wy
  obtain ⟨k,v⟩ := l.smallDrum w
  rw [el,er,h,Face.comparison,J]
  exact ⟨_,k,v,by rw [Int.add_comm,Int.emod_emod]⟩

theorem exact (_J : p.J=a.J) (l : p.book.L i x) (w : p.book.Q i y)
    (el : p.enc x=ℓ.l) (er : p.enc y=q.l) (h : n=ℓ.sum a q u)
    (both : Face.Match a .ordinary ℓ q) :
    p.dec (a.comparison n)=valSum x y := by
  rw [h,both.comp_tot,ite_eq_left rfl,←el,←er,p.dec_sum l w]

def known (p : Frame D E G T) (c : Card D E G) (r : Compare.Report D E G) (b : Mode) :=
  if b=.ordinary then c.read r else p.book.read r (p.dec (p.J-1))

theorem correct (J : p.J=a.J) (l : p.Left i c r b x) (w : p.Right i c r b y)
    (el : p.enc x=ℓ.l) (er : p.enc y=q.l) (h : n=ℓ.sum a q u)
    (both : Face.Match a b ℓ q) :
    p.book.read r (p.dec (a.comparison n))=p.known c r b := by
  unfold known
  split
  · rename_i e
    subst b
    rw [p.exact J l.1 w.1 el er h both]
    exact (Book.verified l.1 w.1 (l.2.2.2.1 rfl) (w.2.2.2.1 rfl)).status
  · rename_i e
    rw [h,both.comp_tot,ite_eq_right e,J]

theorem maximal (J : p.J=a.J) (l : p.Left i c r .ordinary x) (w : p.Right i c r .ordinary y)
    (low : group (p.book.tag i)=none)
    (el : p.enc x=ℓ.l) (er : p.enc y=q.l) (h : n=ℓ.sum a q u)
    (both : Face.Match a .ordinary ℓ q) :
    a.comparison n=a.J-1 ↔ fullCard c := by
  have v := Book.verified l.1 w.1 (l.2.2.2.1 rfl) (w.2.2.2.1 rfl)
  rw [h,both.comp_tot,ite_eq_left rfl,←el,←er,←J,←p.cells.add]
  exact (p.edge (p.ok l.1 w.1)).trans (v.edge low)

theorem realize (J : p.J=a.J)
    (d : p.book.Selected (p.book.tag i) r (p.dec (a.comparison n)) c)
    (reserve : reserved (p.book.tag i) r)
    (paid : ¬p.book.costly (p.dec (a.comparison n)) i)
    (guard : a.mode n≠.ordinary → ∃ g, p.book.tag i=.inr g) :
    ∃ x y, p.Left i c r (a.mode n) x ∧ p.Right i c r (a.mode n) y ∧
      p.enc x+p.enc y=a.ask n := by
  by_cases e : a.mode n=.ordinary
  · obtain ⟨x,y,l,w,f,u,v,g,h⟩ := d.serve (p.cells.reading _) reserve paid
    refine ⟨x,y,⟨l,g,reserve,fun _ => u,by simp [e]⟩,
      ⟨w,h,reserve,fun _ => v,by simp [e]⟩,?_⟩
    rw [←p.cells.add,f,Scale.ask,ite_eq_left e]
    change p.enc (p.dec (a.comparison n))=_
    rw [p.reduced,J]
    exact Int.emod_emod _ _
  · obtain ⟨g,b⟩ := guard e
    refine ⟨fun _ => 0,fun _ => 0,
      ⟨fun s => (Book.high_zero b s).1,(Book.free_high b (y:=fun _ => 0)).1,
        reserve,fun a => (e a).elim,fun _ => rfl⟩,
      ⟨fun s => (Book.high_zero b s).2,(Book.free_high b (x:=fun _ => 0)).2,
        reserve,fun a => (e a).elim,fun _ => rfl⟩,?_⟩
    rw [p.zero,Int.add_zero,Scale.ask,ite_eq_right e]

end Frame
end
end GSH.Panes

