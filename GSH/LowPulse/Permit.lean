module

public import GSH.LowPulse.Extremes

@[expose] public section

/-!
Side predicates for the supplementary panels. Their blocks
are read in a left-zero position on a requested witness.
-/
set_option autoImplicit false
namespace GSH.LowPulse
open Signals Pack Count
variable {k c : Nat} {δ : Int} {E : Fin 2 → Type} {D : Stages.Demand 2}
    {a : Ready E D δ k c} {H G C : Type} {p : Keys a H G C}

noncomputable section
open Classical
namespace Layer
variable (b : Layer p) {x y z : b.V} {t : a.T} {e : Extreme}

def slab := Block.uniform _ p.pal.pos b.listed

abbrev legal (z : b.V) := b.slab.ok z
def code (z : b.V) : Locks
  | 0 => ((b.slab.pin z false).map Prod.fst).getD 0
  | 1 => ((b.slab.pin z true).map Prod.fst).getD 0
  | 2 => 0

theorem situated {w : Bool} {j : b.J} (h : b.slab.pin z w=some j) :
    ∃ i, b.code z i=j.1 := by
  cases w
  · exact ⟨0,by simp [code,h]⟩
  · exact ⟨1,by simp [code,h]⟩

theorem stable (l : b.L t x) (q : b.locks t=b.code z) :
    b.slab.stable (b.L t) x z := by
  intro w j h x' l'
  have d : b.blocked t j.1 := by unfold blocked; rw [q];exact b.situated h
  exact (b.lock l' d j.2).trans (b.lock l d j.2).symm

theorem good (l : b.L t x) (r : b.R t y) : b.slab.ok (valSum x y) :=
  fun j => (b.pair t j).good (l j) (r j)
theorem boundL (l : b.L t x) : b.slab.range x :=
  fun j => (b.pair t j).lb (l j)
theorem boundR (r : b.R t y) : b.slab.range y :=
  fun j => (b.pair t j).rb (r j)

def LL (t : a.T) (e : Extreme) (x : b.V) := b.L t x ∧ Block.sideL (b.L t) e x
def RR (t : a.T) (e : Extreme) (y : b.V) := b.R t y ∧ b.slab.sideR (b.L t) e y

theorem read (l : b.LL t e x) (r : b.RR t e y) :
    b.slab.edges (valSum x y)=e :=
  b.slab.verified (fun _ g => b.good g r.1) l.1 l.2 r.2

theorem split (t : a.T) (z : b.V) (ok : b.legal z)
    (q : b.locks t=b.code z) :
    ∃ x y, b.LL t (b.slab.edges z) x ∧ b.RR t (b.slab.edges z) y ∧ valSum x y=z := by
  obtain ⟨x,y,l,r,h⟩ := b.full t z ok
  subst z
  exact ⟨x,y,⟨l,b.slab.edgesL (fun _ d => b.good d r)⟩,
    ⟨r,b.slab.edgesR l (b.stable l q)⟩,rfl⟩

end Layer
end
end GSH.LowPulse

