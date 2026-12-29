module

public import GSH.Ledger.Decode

@[expose] public section

/-!
The right calculates the information needed at agreement
from its own summands and the published extreme bits.
Additional informed-only vetoes are separate predicates.
-/
set_option autoImplicit false
namespace GSH.Ledger
open Stages LowPulse Reservoir Pack
variable {k c : Nat} {δ : Int} {E U : Fin 2 → Type} {D : Demand 2}
    {a : Ready E D δ k c} {H G C : Type} {p : LowPulse.Keys a H G C}
    {r : Payload a U}

noncomputable section
open Classical
namespace Layout
variable (L : Layout p r)
    {x y z : L.Piece} {t u : a.T} {f : Form} {w v i j : Int}

def record (t : a.T) (y : L.Piece) : Summary :=
  ⟨L.marker t+y.addr,(r.profile t).1 0,(r.profile t).2.1,L.pad t+y.trunc,
    (r.profile t).1 1,2+y.bias⟩

structure Left (L : Layout p r) (t : a.T) (x : L.Piece) : Prop where
  tuple : r.left p t x.main x.aux
  addr : x.addr=L.marker t
  trunc : x.trunc=L.pad t
  bias : x.bias=2

structure RawR (L : Layout p r) (t : a.T) (y : L.Piece) : Prop where
  tuple : r.right p t y.main y.aux
  addr : Digit L.sizes.G (L.marker t+y.addr)
  trunc : Digit L.trunc (L.pad t+y.trunc)
  bias : Digit 100 (2+y.bias)

def Right (t : a.T) (y : L.Piece) :=
  L.RawR t y ∧ (L.record t y).permitted L.sizes

theorem left_range (l : L.Left t x) : (L.form x).Range L.sizes := by
  have d := a.R.lb l.tuple.1.1
  refine ⟨sign ?_,L.fixed.signed (fun j => d ⟨0,j⟩),
    L.signals.signed (L.panels.boundL l.tuple.2.1),sign ?_,
    L.later.signed (fun j => d ⟨1,j⟩),?_⟩
  · change Digit _ x.addr;rw [l.addr];exact L.mark_ok _
  · change Digit _ x.trunc;rw [l.trunc];exact L.valid _
  · change Signed 100 x.bias;rw [l.bias];unfold Signed;omega

theorem right_range (h : L.RawR t y) : (L.form y).Range L.sizes := by
  have d := a.R.rb h.tuple.1.1
  refine ⟨?_,L.fixed.signed (fun j => d ⟨0,j⟩),
    L.signals.signed (L.panels.boundR h.tuple.2.1),?_,
    L.later.signed (fun j => d ⟨1,j⟩),?_⟩
  · have := h.addr
    have := L.mark_ok t
    change Signed _ y.addr
    unfold Digit Signed at *;omega
  · have := h.trunc
    have := L.valid t
    change Signed L.trunc y.trunc
    unfold Digit Signed at *;omega
  · have := h.bias
    change Signed 100 y.bias
    unfold Digit Signed at *;omega

theorem lower_bound (l : L.Left t x) : 1≤L.encode x ∧ L.encode x<L.sizes.order :=
  (L.left_range l).left l.bias

theorem upper_bound (h : L.Right t y) : Signed L.sizes.order (L.encode y) :=
  (L.right_range h.1).right h.1.bias

theorem box (l : L.Left t x) (h : L.RawR t y) :
    L.Good (L.add x y) ∧ (L.form (L.add x y)).Box L.sizes := by
  obtain ⟨m,n,_⟩ := r.valid p l.tuple h.tuple
  refine ⟨⟨m,n⟩,?_,L.fixed.valid (m 0),L.signals.valid n,?_,
    L.later.valid (m 1),?_⟩
  · change Digit _ (x.addr+y.addr);rw [l.addr];exact h.addr
  · change Digit _ (x.trunc+y.trunc);rw [l.trunc];exact h.trunc
  · change Digit 100 (x.bias+y.bias);rw [l.bias];exact h.bias

end Layout
end
end GSH.Ledger

