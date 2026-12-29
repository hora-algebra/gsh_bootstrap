module

public import GSH.Mixed.PulseTail

@[expose] public section

/-! Comparison after every common literal prefix. The register values
are compared. The finite reader may occupy different states. -/
set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Geom.Tape Avoider
open scoped Classical
noncomputable section
variable {α M V D I : Type} {d q : Nat} {a : α}
    {Q : Inquiry (Symbol α M D d) I V} {read : Q.Reader} {T : Action α M V}
    {b : V} {t t' x x' y y' u v e : Tape α M D d}

def Replay (T : Action α M V) (read : Q.Reader) (t t' : Tape α M D d) :=
  ∀ l x y, t=l++x → t'=l++y → ∀ z,
    (read.pass T (read.C.act l,z) x).2=(read.pass T (read.C.act l,z) y).2

theorem Replay.empty : Replay T read [] [] := by
  intro l x y h k z
  rw [List.append_cancel_left (h.symm.trans k)]

theorem Canonical.extract (c : Canonical x) (u : Tape α M D d) :
    between (x++u) 0 (headAt x)=x := by
  rw [between,index_zero,c.index_eq,List.take_left,List.drop_zero]

theorem Smooth.initial_prod (laws : Laws T) (sx : Canonical x) (sy : Canonical y)
    (eq : headAt x=headAt y) (le : headAt x≤q)
    (s : Smooth a (x++u) (y++v) q) :
    prod T x=prod T y := by
  have h := s.prod_eq laws (Nat.zero_le _) le
  rw [sx.extract,eq,sy.extract] at h
  exact h

structure PrefixPair (a : α) (q : Nat)
    (t x u t' y v : Tape α M D d) : Prop where
  base : Canonical t
  base' : Canonical t'
  arg : Canonical x
  arg' : Canonical y
  same : headAt t=headAt t'
  size : headAt x=headAt y
  upto : headAt (t++x)≤q
  smooth : Smooth a (t++x++u) (t'++y++v) q

namespace PrefixPair
variable (h : PrefixPair a q t x u t' y v)
include h

theorem finish : headAt (t++x)=headAt (t'++y) := by
  rw [head_advance,head_advance,h.same,h.size]

theorem whole : Canonical (t++x) := h.base.add.mpr h.arg

theorem whole' : Canonical (t'++y) := h.base'.add.mpr h.arg'

theorem price (laws : Laws T) : prod T x=prod T y := by
  have s := h.smooth.prod_eq laws
    (show headAt t≤headAt (t++x) from by rw [head_advance];omega) h.upto
  unfold between at s
  rw [h.whole.index_eq,List.take_left,List.append_assoc,h.base.index_eq,List.drop_left,
    h.finish,h.same,h.whole'.index_eq,List.take_left,List.append_assoc,h.base'.index_eq,List.drop_left] at s
  exact s

end PrefixPair

end
end GSH.Mixed.Cold
