module

public import GSH.Incidence.Record

@[expose] public section

/-!
Endpoint test of §18.3. The comparison of the two exposed
positions is evaluated without absolute coordinates in the
finite syntax. It uses the short test at both ends. The bound on
the truncated gap follows already from the first trim.
-/
set_option autoImplicit false
namespace GSH.Incidence
open Mixed Mixed.PacketSpec
open scoped Classical
noncomputable section

variable {A M V Aux : Type} {T : Avoider.Action A M V}
    {p : Param} {U : Beacon.Tables p} {n : Nat} {D : Beacon.Ports U n}
    {b : Nat}
open Geom

variable {d : Nat} {k j : Kind} {e h : Fin (3*d+1)}
    {r t : Record D M V b Aux} {u v : Nat}

def near (x : Option (Gap b)) (m a : Nat) :=
  ∃ i, x=some i ∧ i.exact=true ∧ i.span.val≤m ∧ i.span.val=a

def mate (d : Nat) (k : Kind) (r : Record D M V b Aux) (e : Fin (3*d+1))
    (j : Kind) (t : Record D M V b Aux) (h : Fin (3*d+1)) (gap : Nat) :=
  k.left ∧ k.right=false ∧ j.left=false ∧ j.right ∧
    ∃ y x, near r.y (3*d) y ∧ near t.x (3*d) x ∧ h.val ≤ x ∧
      y+gap+(x-h.val)=e.val

variable {δ : Nat}

theorem mate.short (a : mate d k r e j t h δ) : δ≤3*d := by
  obtain ⟨_,_,_,_,y,x,_,_,_,eq⟩ := a
  omega

theorem mate.cap :
    mate d k r e j t h (min δ (3*d+1)) ↔ mate d k r e j t h δ := by
  by_cases w : δ≤3*d+1
  · rw [Nat.min_eq_left w]
  exact ⟨fun a => False.elim (by have := a.short;omega),
    fun a => False.elim (by have := a.short;omega)⟩

/-- The absolute-coordinate formulation at v = output of A,
u = input of B, in the retained spelling. -/
def joined (d : Nat) (k : Kind) (r : Record D M V b Aux) (e : Fin (3*d+1)) (v : Nat)
    (j : Kind) (t : Record D M V b Aux) (h : Fin (3*d+1)) (u : Nat) :=
  k.left ∧ k.right=false ∧ j.left=false ∧ j.right ∧
    ∃ y x a, near r.y (3*d) y ∧ near t.x (3*d) x ∧ v≤a ∧ u≤a ∧
       a+y=v+e.val ∧ a+h.val=u+x

theorem mate.iff (le : v≤u) :
    mate d k r e j t h (min (u-v) (3*d+1)) ↔ joined d k r e v j t h u := by
  rw [mate.cap]
  refine ⟨?_,?_⟩
  · rintro ⟨a,c,f,m,y,x,l,w,_,_⟩
    exact ⟨a,c,f,m,y,x,u+(x-h.val),l,w,by omega,by omega,by omega,by omega⟩
  · rintro ⟨a,c,f,m,y,x,i,l,w,_,_,_,_⟩
    exact ⟨a,c,f,m,y,x,l,w,by omega,by omega⟩

end
end GSH.Incidence
