module

public import GSH.High.Sectors
public import GSH.High.Bounds
public import GSH.High.Thin
public import GSH.Mix.Products
public import GSH.Rows

@[expose] public section

/-!
Paths are expressed in coordinates from the proposed origin.
The row predicate quantifies over all possible left contexts.
-/
set_option autoImplicit false
namespace GSH.High
open GSH.Avoider GSH.Scan GSH.Mix.Keys GSH.Mix.Runs GSH.Mix.Period
open GSH.Mix.Moving (Reading Reads)

variable {n k i j : Nat} {τ x y a t : Int} {A M V : Type}

def cap (q : Tier) (t : Int) := q.B+t%q.L
def reading (s : Step) : Reading := ⟨s.raw,s.rep,s.bit⟩
def block (T : Action A M V) (f : Line A) (l r : Int) := T.prod (cut f l r)

abbrev Markers (A : Type) (F : Frame n τ k) :=
  ∀ i : Nat, Ranks A (F.lev (i+1)).d (k^(20*(F.lev (i+1)).d).toNat)

variable {F : Frame n τ k}

structure Track (Z : Markers A F) (f : Line A) (t : Int) (p : Path) : Prop where
  init : p 0=⟨0,0,false⟩
  bounds : ∀ i, i≤n → 0≤(p i).rep ∧ (p i).rep≤(p i).raw ∧ (p i).raw≤(F.lev i).M
  step : ∀ i, i<n →
    let q := F.lev (i+1)
    Reads ((Z i).future f) (cap q t) (cap q t) q.rho ((p i).raw+q.C) (reading (p (i+1)))

def Pure (F : Frame n τ k) (j : Family n) (f : Line A) : Prop :=
  let q := F.lev (j.h.val+1)
  j.late=true → Low (q.d-1) (98*q.G) (q.W+2*q.G) f

abbrev Piece (M : Type) (s : Family n) := {i : Fin n // s.h.val<i.val} → M × Bool

def piece (T : Action A M V) (s : Family n) (f : Line A) (p : Path) :
    Piece M s := fun i => edge (block T f) p i.val.val

def Possible (T : Action A M V) (Z : Markers A F) (s : Family n)
    (v : Line A) (b : Int) (r : Piece M s) :=
  ∃ (a t e : Int) (f : Line A) (p : Path),
   F.band s a ∧ -10≤e ∧ e≤10 ∧ t=(a+b+e)%F.N ∧ Track Z f t p ∧
   Same 0 (30*F.N) (shift f a) v ∧ piece T s f p=r

def Together (T : Action A M V) (Z : Markers A F)
    (j : Family n) (f : Line A) (t : Int) (s : Family n) (r : Piece M s) :=
  ∃ l, F.band j l ∧ Possible T Z s (shift f l) (t-l) r

def rowLimit (m : Nat) := 1000*(m*m)

def RowsBound (T : Action A M V) (Z : Markers A F) (m : Nat) : Prop :=
  ∀ (j : Family n) (f : Line A) (t : Int), Pure F j f →
    ∀ s : Family n, Small (rowLimit m) (Together T Z j f t s)

end GSH.High
