module

public import GSH.CountClock.Ticket

@[expose] public section

/-!
Construction order for all physical parameters. There is no
choice of further alphabets after the two-stage theorem. The
comparison, address and top orders are determined subsequently.
-/
set_option autoImplicit false
namespace GSH.CountClock
noncomputable section
open Classical Counter
variable {D E H X U : Type} {c : Nat}
    {n m u v w x y z q a b ξ η : Int}
variable {p : Plan E H X} {v₀ : Name D E H}
    {d : D} {e : E} {h : H} {j : X}


def naming (p : Plan E H X) (s : Stock p D U c) (t : s.a.T) : Name D E H :=
  (s.a.R.label t.1 t.2).1

structure Machine (p : Plan E H X) (D U : Type) (c : Nat) where
  kit : Stock p D U c
  window : Panes.Frame D E Group kit.a.T
  projection : ∀ i, window.book.tag i=p.label (naming p kit i)
  turns : Int
  big : 10000000≤turns
  stamps : Marks kit.a.T turns

theorem build (p : Plan E H X) (hd : Listed D) (he : Listed E)
    (hh : Listed H) (hu : Listed U) (c : Nat) : Nonempty (Machine p D U c) := by
  obtain ⟨s⟩ := stock p hd he hh hu c
  have t := Stages.tag_listed s.a.P
  obtain ⟨w,q⟩ := Panes.build hd he (Listed.fin 8) t (fun i => p.label (naming p s i))
  obtain ⟨n,a,⟨m⟩⟩ := Counter.marks t
  exact ⟨⟨s,w,congrFun q,n,a,m⟩⟩

namespace Machine
variable (M : Machine p D U c)

abbrev T := M.kit.a.T
abbrev layout := M.kit.L
abbrev Piece := M.layout.Piece
abbrev Vector := Compare.Word D E Group M.T
abbrev A := M.kit.a.A
abbrev F := M.kit.a.F

def s : Scale where
  W := p.W
  C := p.W*M.layout.sizes.order
  J := M.window.J
  Z := M.turns
  wp := p.wp
  cp := Int.mul_pos p.wp M.layout.sizes.op
  core := Int.dvd_mul_right ..
  jp := Int.le_trans (by decide : (10:Int)≤1000000) M.window.big
  zp := M.big

theorem fits : M.layout.fits M.s := rfl
abbrev core := M.layout.core M.fits
abbrev name (t : M.T) := naming p M.kit t
def data (t : M.T) : Ticket p D U := (M.kit.r.data t).1

theorem listed : Listed M.T := Stages.tag_listed M.kit.a.P
theorem raw (i : M.T) : M.window.book.tag i=p.label (M.name i) := M.projection i

def driver (q : Int) (l : 0<q) (h : q≤p.d) :
    Reservoir.Driver M.layout.sizes (q*M.s.W) where
  L := p.slope q
  wide := M.layout.wide
  pos := Int.mul_pos l p.wp
  slope := p.slope_pos l h
  relation := M.kit.size.trans (p.slope_eq l h)

abbrev Full (D E H : Type) := Stages.Alphabet (s:=2) (fun _ => Name D E H) 4

def project (p : Plan E H X) (w : Answer (Full D E H)) :
    Compare.Report D E Group :=
  w.map fun a => (p.label a.1.2.1,p.label a.2.2.1)

def claim (i : M.T) := project p (M.kit.a.R.claim i)

def report (n : Int) := project p (M.layout.read (M.core.limb n))

def decision (n : Int) :=
  M.window.book.read (M.report n) (M.window.dec (M.s.comparison n))

def table : Table M.s D E where
  decideAt := M.decision
  trimAt := fun n => if Table.openAt (s:=M.s) n then
    ((M.decision n).right.map p.trim).getD 0 else 0

end Machine
end
end GSH.CountClock

