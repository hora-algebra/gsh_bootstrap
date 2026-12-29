module

public import GSH.Reservoir.Observation

@[expose] public section

/-!
A single physical core for all low arms. The only dimensions
chosen after the two-stage system are the address and the
order of a supplementary block with a fixed color palette.
-/
set_option autoImplicit false
namespace GSH.Ledger
open Stages LowPulse Reservoir Pack
variable {k c : Nat} {δ : Int} {E U : Fin 2 → Type} {D : Demand 2}
    {a : Ready E D δ k c} {H G C : Type} {p : LowPulse.Keys a H G C}
    {r : Payload a U}

structure Layout (p : LowPulse.Keys a H G C) (r : Payload a U) where
  addr : Address a.T
  trunc : Int
  wide : 2≤trunc
  pad : a.T → Int
  valid : ∀ t, Digit trunc (pad t)
  zero : ∀ t, pad (a.onA t)=0
  tol : 10≤δ
  choose : 4≤k

noncomputable section
open Classical
namespace Layout
variable (L : Layout p r)

abbrev T (_ : Layout p r) := a.T
abbrev panels (_ : Layout p r) := r.layer p
abbrev V (L : Layout p r) := L.panels.V
abbrev fixed (_ : Layout p r) := a.blockAt 0
abbrev later (_ : Layout p r) := a.blockAt 1
abbrev signals (L : Layout p r) := L.panels.slab

def sizes : Sizes where
  G := L.addr.B
  A := L.fixed.size
  R := L.signals.size
  H := L.trunc
  P := L.later.size
  wide := L.addr.room
  ap := L.fixed.sp
  rp := L.signals.sp
  hp := by have := L.wide;omega
  pp := L.later.sp

def side (t : a.T) : Option a.T :=
  if (p.role t).isSome then some t else none
def marker (t : a.T) := L.addr.val (side (p:=p) t)

theorem mark_active {t : a.A} {h : H} (e : p.target t=some h) :
    L.marker (a.onA t)=L.addr.book.addr (a.onA t) := by
  simp [marker,side,p.active,e,Address.val,Mix.Addresses.Book.atOpt,Mix.Addresses.value]

theorem mark_idle {t : a.T} (e : p.role t=none) : L.marker t=0 := by
  simp [marker,side,e,Address.val,Mix.Addresses.Book.atOpt,Mix.Addresses.value]

theorem mark_ok (t : a.T) : Digit L.sizes.G (L.marker t) := L.addr.safe _

structure Piece (L : Layout p r) where
  main : a.X
  aux : L.V
  addr : Int
  trunc : Int
  bias : Int

def form (x : L.Piece) : Form :=
  ⟨x.addr,L.fixed.enc (block x.main 0),L.signals.enc x.aux,x.trunc,
    L.later.enc (block x.main 1),x.bias⟩

def add (x y : L.Piece) : L.Piece :=
  ⟨valSum x.main y.main,valSum x.aux y.aux,x.addr+y.addr,
    x.trunc+y.trunc,x.bias+y.bias⟩

def encode (x : L.Piece) := (L.form x).enc L.sizes
def lower (x : L.Piece) := (L.form x).base L.sizes

theorem form_sum (x y : L.Piece) : L.form (L.add x y)=(L.form x).add (L.form y) := by
  unfold form add Form.add
  change Form.mk _ (L.fixed.enc (valSum (block x.main 0) (block y.main 0))) _ _
    (L.later.enc (valSum (block x.main 1) (block y.main 1))) _ = _
  rw [L.fixed.add,L.signals.add,L.later.add]

theorem total (x y : L.Piece) : L.encode (L.add x y)=L.encode x+L.encode y := by
  unfold encode
  rw [L.form_sum,Form.plus]

end Layout
end
end GSH.Ledger

