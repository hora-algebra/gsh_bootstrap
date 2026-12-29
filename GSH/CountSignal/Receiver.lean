module

public import GSH.CountSignal.Names

@[expose] public section

/-!
A receiver uses just the actual period and physical length
at its own probe. The preliminary signal can name at most
one full angular index. All mismatch computations inherit
this property from the visible numerical projection.
-/
set_option autoImplicit false
namespace GSH.CountClock
noncomputable section
open Classical Counter
variable {D E H X U : Type} {c : Nat}
    {n m u v w x y z q a b ξ η : Int}
variable {p : Plan E H X} {v₀ : Name D E H}
    {d : D} {e : E} {h : H} {j : X}


structure Pitch (p : Plan E H X) where
  q : Int
  pos : 0<q
  size : q≤p.d

theorem pitch {q : Int} (l : 0<q) (h : q≤p.d) : ∃ i : Pitch p, i.q=q := ⟨⟨q,l,h⟩,rfl⟩

namespace Machine
variable (M : Machine p D U c) (g : Pitch p)
abbrev drive := M.driver g.q g.pos g.size
abbrev bank := (M.drive g).bank
def view (n : Int) := (M.bank g).read n
def signal (n : Int) := M.layout.J (M.view g n)
def offer (n : Int) := M.layout.offer (M.view g n)
def seek (n : Int) := M.layout.demand (M.view g n)
def link (n m : Int) := M.layout.Linked (M.view g n) (M.view g m)

theorem one {i j : X} (h : M.signal g n i) (e : M.signal g n j) : i=j :=
  M.layout.unique h e

theorem list (n : Int) (k : Group) : Mix.Small (M.offer g n k) 4 :=
  M.layout.four _ _

theorem entry {k : Group} {y : Color} (e : M.link g n m k)
    (h : M.seek g m k y) : M.offer g n k y :=
  M.layout.supplies e h

theorem caught (h : M.signal g n j) (e : M.link g n m (p.informed j).1) :
    M.seek g m (p.informed j).1 (p.informed j).2 := by
  have a : M.kit.p.group j=(p.informed j).1 := congrFun M.kit.group j
  have b : M.kit.p.color j=(p.informed j).2 := congrFun M.kit.color j
  have v := M.layout.permitted (h:=j) (w:=M.view g n) (v:=M.view g m)
    (a ▸ e) h
  rw [a,b] at v
  exact v

theorem period (n z : Int) :
    M.view g (n+z*M.layout.sizes.B)=M.view g n :=
  (M.bank g).unchanged _ _

theorem drop (d : n=g.q*m+u+z*(g.q*M.s.period)) :
    M.view g n=M.view g (g.q*m+u) :=
  M.layout.translated (M.drive g) M.fits d

theorem no_short (lo : -(3*(g.q*p.W))≤n) (hi : n≤3*(g.q*p.W)) (j : X) :
    ¬M.signal g n j := M.layout.short (M.drive g) ⟨lo,hi⟩ _

theorem static {r s p₀ a₀ e₀ c₀ : Int}
    (left : c₀=p₀+a₀+e₀) (free : e₀=z*M.layout.sizes.B)
    (small : -(2*(g.q*p.W))≤a₀-(s-p₀) ∧ a₀-(s-p₀)≤2*(g.q*p.W)) (k : Group) :
    M.link g (r-s) (r-c₀) k := M.layout.regular_link (M.drive g) left free small _ k

end Machine
end
end GSH.CountClock

