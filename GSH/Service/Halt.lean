module

public import GSH.Service.Brief

@[expose] public section

/-!
The common evaluation gap for left and right numerical claims.
Its offset from the aligned entrance is measured in letters.
-/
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

namespace PortRef
variable {d i j : Nat} {m : PortRef A M V D b Aux g.d}
    {t : Incidence.Program A M V D b Aux g.d}

def haltAt (m : PortRef A M V D b Aux d) (s : GSH.Sites.Scale) :=
  m.input+100*s.δ-m.data.val.startTrim.val

theorem halt_eq (m : PortRef A M V D b Aux g.d) (size : Wide s g.d L) :
    (m.haltAt s:Int)=m.left+100*s.δ := by
  have := size.facts
  have := size.large
  unfold haltAt left
  omega

theorem Known.halt (h : m.Known L t) (size : Wide s g.d L) :
    m.input≤m.haltAt s ∧ m.haltAt s≤m.output := by
  have := size.facts
  have := size.large
  have := size.long
  have := h.long
  unfold haltAt
  omega

def Till (x : PortData A M V D b Aux d) (s : GSH.Sites.Scale) (L : Nat)
    (t : Incidence.Program A M V D b Aux d) (j k : Nat) :=
  ∃ i, Spot L t i k x ∧ (PortRef.mk x i k).haltAt s=j

theorem till_arc (x : PortData A M V D b Aux g.d)
    (size : Wide s g.d L) (ha : Listed A) (hm : Listed M)
    (hd : Listed (Record D M V b Aux)) : Arc (Till x s L) := by
  have := size.facts
  have := size.large
  have a := Spot.witness x ha hm hd (L:=L) (by omega)
  apply ((Arc.delta (100*s.δ-x.val.startTrim.val)).prior a).iff
  intro t i j _ _
  constructor
  · rintro ⟨k,_,e,z⟩
    refine ⟨k,z,?_⟩
    simp only [haltAt]; omega
  · rintro ⟨k,y,h⟩
    simp only [haltAt] at h
    exact ⟨k,by omega,by omega,y⟩

end PortRef
end
end GSH.Mixed.Cold
