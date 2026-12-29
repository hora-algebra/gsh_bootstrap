module

public import GSH.Mixed.ActiveFrame

@[expose] public section

/-!
Coordinates of a nonempty declaration. The two letter gaps
and one finite code determine the full active frame. The
interior may be arbitrarily long. No extra adjacency assumption
is used on the two adjacent ordered zero-width steps.
-/
set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Geom.Tape Avoider
open scoped Classical
noncomputable section
variable {α M D : Type} {d L : Nat}

def Spot (L : Nat) (t : Tape α M D d) (i j : Nat) (a : Basis α M D d) :=
  ∃ u f v, ActiveFrame L t u f v ∧ headAt u=i ∧ endAt u f=j ∧ Basis.erase f=a

namespace Spot
variable {a b : Basis α M D d} {t : Tape α M D d} {i j k m : Nat}
variable {u v : Tape α M D d} {f : Frame α M D d}

theorem here (h : ActiveFrame L t u f v) :
    Spot L t (headAt u) (endAt u f) (Basis.erase f) :=
  ⟨u,f,v,h,rfl,rfl,rfl⟩

theorem portion (h : Spot L t i j a) : i+L≤j ∧ j≤headAt t ∧ a.val.kind≠.passive := by
  obtain ⟨u,f,v,e,rfl,rfl,rfl⟩ := h
  exact ⟨e.length,e.inside,e.active⟩

theorem order (h : Spot L t i j a) (r : Spot L t k m b) :
    j≤k ∨ (i=k ∧ j=m ∧ a=b) ∨ m≤i := by
  obtain ⟨_,_,_,l,rfl,rfl,rfl⟩ := h
  obtain ⟨_,_,_,p,rfl,rfl,rfl⟩ := r
  rcases l.order p with lo|⟨rfl,rfl,rfl⟩|hi
  · exact .inl lo
  · exact .inr (.inl ⟨rfl,rfl,rfl⟩)
  exact .inr (.inr hi)

theorem sameend (h : Spot L t i j a) (r : Spot L t k j b) (pos : 0<L) :
    i=k ∧ a=b := by
  have := h.portion
  have := r.portion
  rcases h.order r with lo|mid|hi
  · omega
  · exact ⟨mid.1,mid.2.2⟩
  omega

theorem prior (h : Spot L t i j a) (r : Spot L t k m b) (lt : j<m) : j≤k := by
  have := h.portion
  rcases h.order r with lo|mid|hi <;> omega

theorem next (h : Spot L t i j a) (r : Spot L t k m b) (lt : i<k) : j≤k := by
  have := r.portion
  rcases h.order r with lo|mid|hi <;> omega

theorem quiet (h : Spot L t i j a) (r : Spot L t k m b)
    (left : i<m) (right : m<j) : False := by
  have := r.prior h right
  omega

def Begins (L : Nat) (a : Basis α M D d) (t : Tape α M D d) (i : Nat) :=
  ∃ j, Spot L t i j a

def Ends (L : Nat) (a : Basis α M D d) (t : Tape α M D d) (j : Nat) :=
  ∃ i, Spot L t i j a

def Output (L : Nat) (t : Tape α M D d) (j : Nat) :=
  ∃ a, Ends L a t j

theorem first (pos : 0<L) : Spot L t i j a ↔
    Begins L a t i ∧ Ends L a t j ∧ i<j ∧ ¬∃ m, i<m ∧ m<j ∧ Output L t m := by
  constructor
  · intro h
    have := h.portion
    refine ⟨⟨j,h⟩,⟨i,h⟩,by omega,?_⟩

    rintro ⟨m,l,r,b,k,p⟩
    exact h.quiet p l r
  · rintro ⟨⟨m,p⟩,⟨k,q⟩,l,r⟩
    rcases Nat.lt_trichotomy m j with o|e|o
    · have := p.portion
      exact (r ⟨m,by omega,o,a,i,p⟩).elim
    · exact e ▸ p
    exact (p.quiet q l o).elim

theorem installed {s : GSH.Sites.Scale} {V : Type} {g : RawScale}
    {T : Action α M V} {R : Raw α g} {C : Code α M} {A : Timeline T R s C L D}
    {a : Basis α M D g.d} (h : Spot L A.text i j a) :
    ∃ u f v, Geom.Installed A u f v ∧ headAt u=i ∧ endAt u f=j ∧ Basis.erase f=a := by
  obtain ⟨u,f,v,⟨m,n,b⟩,l,r,s⟩ := h
  exact ⟨u,f,v,⟨m,n,b⟩,l,r,s⟩

end Spot
end
end GSH.Mixed.Cold

