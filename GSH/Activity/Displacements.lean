module

public import GSH.Activity.West

@[expose] public section

/-! Regular tests of a displaced left endpoint and of a
difference of coordinates in a cyclic channel. -/
set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Geom.Tape Avoider Dispatch PacketSpec
open scoped Classical
noncomputable section
variable {A M V H Y E : Type} {T : Action A M V} {p : Param}
    {s : GSH.Sites.Scale} {g : RawScale} {R : Raw A g}
    {C : Code A M} {L : Nat}
    {K : Dispatch.Service T p} {P : Pinning.Config E K.n K.τ}
open Incidence
variable {U : Beacon.Tables p} {n b : Nat} {D : Beacon.Ports U n} {Aux : Type}
open GSH.Recall
variable {d : Nat} {w v : Journal A M (Record D M V b Aux) g.d} {i j h r q z : Nat}
    {a c : PortRef A M V D b Aux g.d}
namespace Arc
variable {v : Tape A M Y d → Nat → Nat → Prop}

theorem displaced (e : Arc v) (k : Int) :
    Arc (fun t i j => ∃ x : Nat, (x:Int)=(i:Int)+k ∧ x≤j ∧ v t x j) := by
  by_cases h : 0≤k
  · apply ((delta k.toNat).between e).iff
    intro t i j _ _
    constructor
    · rintro ⟨x,_,l,u,b⟩;exact ⟨_,by omega,l,b⟩
    rintro ⟨x,l,u,b⟩;exact ⟨_,by omega,u,by omega,b⟩
  apply ((delta (-k).toNat).prior e).iff
  intro t i j l _
  constructor
  · rintro ⟨x,a,b,y⟩;exact ⟨_,by omega,by omega,y⟩
  rintro ⟨x,a,_,y⟩;exact ⟨_,by omega,by omega,y⟩

theorem closes {m : Int} (pos : 0<m) (a b : Int) :
    Arc (fun (_ : Tape A M Y d) i j => Mix.Carry.Close m (j-i:Int) a b) := by
  apply ((Marked.position pos).left.two (Marked.position pos).right
    (fun i j => Mix.Carry.Close m (j-i) a b)).iff
  intro t i j _ _
  exact Almanac.adjust (Mix.Residues.congr_sub (Int.emod_emod _ _) (Int.emod_emod _ _))

theorem distant (δ : Nat) :
    Arc (fun (_ : Tape A M Y d) i j => (δ:Int)≤5*(j-i:Int)) := by
  apply (limit ((δ+4)/5)).iff
  intro _ _ _ _ _
  omega

end Arc
end
end GSH.Mixed.Cold
