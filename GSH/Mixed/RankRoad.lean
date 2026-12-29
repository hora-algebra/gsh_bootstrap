module

public import GSH.Mixed.Joined

@[expose] public section

set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Geom.Tape Avoider GSH.Recall PacketSpec
open scoped Classical
noncomputable section
variable {α M V D : Type} {d g δ r i j k q m n N : Nat}
    {P Q : Line} {p : Param}
    {w v : Journal α M D d}


variable {r' i' j' q' : Nat}

namespace Road
variable (h : Road P Q r r')
include h

theorem symm : Road Q P r' r := ⟨h.right,h.left,h.suffix.symm⟩

theorem earlier (i j : Nat) :
    P.earlier (r+i) (r+j)=Q.earlier (r'+i) (r'+j) := by
  have x (n : Nat) : (P.earlier (r+i) (r+j)≤n) ↔ (Q.earlier (r'+i) (r'+j)≤n) := by
    rw [P.earlier_le,Q.earlier_le,Line.step_suffix h.left,Line.step_suffix h.right,
      h.suffix]
    omega
  exact Nat.le_antisymm ((x _).mpr (Nat.le_refl _)) ((x _).mp (Nat.le_refl _))

theorem past (a : P.Measured δ g) (b : Q.Measured δ g)
    (u : Rank p) (x : NamedPast P δ (r+i) (r+q) u) :
    NamedPast Q δ (r'+i) (r'+q) u := by
  obtain ⟨z,w,l,m⟩ := x
  have y := (h.live i).mp z
  refine ⟨y,(h.live q).mp w,by omega,?_⟩
  rw [Line.slot_suffix h.left a z.2 z.1,h.suffix] at m
  rw [Line.slot_suffix h.right b y.2 y.1]
  exact m

theorem trace (a : P.Measured δ g) (b : Q.Measured δ g)
    (u : Recent p) (x : RankTrace P δ u r (r+i) (r+j) (r+q)) :
    RankTrace Q δ u r' (r'+i) (r'+j) (r'+q) := by

  obtain ⟨l,o,t,⟨v,e,p₀⟩,z,k,s,f⟩ := x
  refine ⟨by omega,by omega,by omega,⟨v,e,h.past a b _ p₀⟩,?_,k,?_,?_⟩
  · unfold Restart at z ⊢
    split at z
    · exact ⟨by have := z.1;omega,(h.live q).mp z.2⟩
    exact h.past a b _ z
  · rwa [←h.earlier _ _]
  rw [Line.step_suffix h.left,h.suffix] at f
  rw [Line.step_suffix h.right]
  omega

end Road
end
end GSH.Mixed.Cold

