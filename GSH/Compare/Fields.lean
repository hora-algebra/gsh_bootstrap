module

public import GSH.Compare.Book

@[expose] public section

/-! Projection of ordinary and additional summands. -/
set_option autoImplicit false
namespace GSH.Compare
noncomputable section
open Classical
variable {D E G T : Type} {d f : D} {e h : E} {g k : G} {i j : T}

namespace Book
variable {a : Book D E G T} {x y z : Word D E G T} {r : Report D E G}

theorem L.initial (l : a.L i x) : lhs (a.tag i) (first x) := fun v => l (.base v)
theorem Q.initial (w : a.Q i y) : rhs (a.tag i) (first y) := fun v => w (.base v)
theorem near.initial (n : a.near x y z) : Compare.near (first x) (first y) (first z) :=
  fun v => n (.base v)
theorem passes.initial (u : a.passes y 100) : tested (first y) :=
  fun l k h => u (.base (l,k)) h

theorem passes.zero (a : Book D E G T) : a.passes (fun _ => 0) 100 :=
  fun s _ => ⟨0,permitted.zero s,0,by decide,by decide,rfl⟩

theorem L.low (l : a.L i x) (v : a.tag i=.inl (d,e)) :
    (∀ j, x (.west j)=one) ∧ x .home=a.adr.book.addr i ∧ x .void=a.adr.book.addr i := by
  refine ⟨fun j => ?_,?_,?_⟩
  · have k : (a.west i j).L (x (.west j)) := l (.west j)
    simp only [west,v] at k;exact k
  · have k : (a.home i).L (x .home) := l .home
    simp only [home,v] at k;exact k
  · have k : (a.void i).L (x .void) := l .void
    simp only [void,v] at k;exact k

theorem Q.low (w : a.Q i y) (v : a.tag i=.inl (d,e)) :
    (∀ j, y (.east j)=far) ∧ y .flip=a.adr.book.addr i := by
  refine ⟨fun j => ?_,?_⟩
  · have k : (a.east i j).R (y (.east j)) := w (.east j)
    simp only [east,v] at k;exact k
  · have k : (a.flip i).R (y .flip) := w .flip
    simp only [flip,v] at k;exact k

theorem L.high (l : a.L i x) (v : a.tag i=.inr g) :
    (∀ j, i≠j → x (.west j)=0 ∧ x (.east j)=0) ∧ x .home=0 ∧ x .flip=0 ∧ I (x (.west i)) := by
  refine ⟨fun j n => ?_,?_,?_,?_⟩
  · have k : (a.west i j).L (x (.west j)) := l (.west j)
    have u : (a.east i j).L (x (.east j)) := l (.east j)
    simp only [west,east,v,n,↓reduceIte] at k u
    exact ⟨k,u⟩
  · have k : (a.home i).L (x .home) := l .home
    simp only [home,v] at k;exact k
  · have k : (a.flip i).L (x .flip) := l .flip
    simp only [flip,v] at k;exact k
  · have k : (a.west i i).L (x (.west i)) := l (.west i)
    simp only [west,v,↓reduceIte] at k;exact k

theorem Q.high (w : a.Q i y) (v : a.tag i=.inr g) :
    J (y (.west i)) ∧ y (.east i)=0 ∧ y .void=0 := by
  refine ⟨?_,?_,?_⟩
  · have k : (a.west i i).R (y (.west i)) := w (.west i)
    simp only [west,v,↓reduceIte] at k;exact k
  · have k : (a.east i i).R (y (.east i)) := w (.east i)
    simp only [east,v,↓reduceIte] at k;exact k
  · have k : (a.void i).R (y .void) := w .void
    simp only [void,v] at k;exact k

theorem high_zero (v : a.tag i=.inr g) (s : Slot D E G T) :
    (a.rule i s).L 0 ∧ (a.rule i s).R 0 := by
  have b : defaultL.L 0 ∧ defaultL.R 0 := ⟨rfl,valid⟩
  have c : defaultR.L 0 ∧ defaultR.R 0 := ⟨valid,rfl⟩
  cases s with
  | base r =>
    simp only [rule,v]
    exact High.null (g:=g) r.2
  | west t =>
    simp only [rule,west,v]
    split
    · exact ⟨inner,outer⟩
    · exact b
  | east t =>
    simp only [rule,east,v]
    split
    · exact c
    · exact b
  | home | flip =>
    simp only [rule,home,flip,v]
    exact ⟨rfl,a.adr.safe none⟩
  | void =>
    simp only [rule,void,v]
    exact ⟨a.adr.safe none,rfl⟩

theorem L.admits (l : a.L i x) (v : a.tag i=.inr g) (s : Slot D E G T) : permitted s (x s) := by
  cases s with
  | base r =>
    have u := l.initial
    rw [v] at u
    exact Compare.admits u r
  | west j =>
    by_cases q : i=j
    · subst j;exact (l.high v).2.2.2
    · rw [((l.high v).1 j q).1];exact inner
  | home => exact (l.high v).2.1
  | east | flip | void => trivial

theorem L.nonneg (l : a.L i x) (v : a.tag i=.inr g) (s : Slot D E G T) : 0≤x s := by
  simpa using ((a.rule i s).good (l s) (high_zero v s).2).1

theorem Q.nonneg (w : a.Q i y) (v : a.tag i=.inr g) (s : Slot D E G T) : 0≤y s := by
  simpa using ((a.rule i s).good (high_zero v s).1 (w s)).1

end Book
end
end GSH.Compare

