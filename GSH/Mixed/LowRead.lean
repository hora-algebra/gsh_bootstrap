module

public import GSH.Mixed.Owner

@[expose] public section

/-!
Ordered marked-interval tests for the mate rule. The test for
a later end uses the beginning of the same later frame, not
a guess at its length. The earlier frame may already have
ended in a different component of the marked interval.
-/
set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Geom.Tape Avoider GSH.Incidence GSH.Mixed.PacketSpec
open scoped Classical
noncomputable section
variable {α M V Aux : Type} {p : Param} {U : GSH.Beacon.Tables p} {s d L b : Nat}
  {D : GSH.Beacon.Ports U s}


namespace PortData
variable (a c : PortData α M V D b Aux d)
    (L : Nat) (t : Incidence.Program α M V D b Aux d) (i j : Nat)

def Joint := ∃x y, (PortRef.mk a x i).Mate (PortRef.mk c y j) L t
def Incoming := ∃j, ∃ c : PortData α M V D b Aux d, Joint c a L t j i
def Outgoing := ∃j, ∃ c : PortData α M V D b Aux d, Joint a c L t i j
def Opening := ∃x, (PortRef.mk a x i).Open L t
def Single := ∃x, (PortRef.mk a x i).Alone L t
def Hold := ∃x y, (PortRef.mk a x i).Own (PortRef.mk c y j) L t

variable {L t i j}
variable (ha : Listed α) (hm : Listed M) (hd : Listed (Record D M V b Aux))
    (pos : 0<L)
include ha hm hd pos


theorem joint : Arc (Joint a c L) := by
  have h : Arc (fun (_ : Incidence.Program α M V D b Aux d) u v =>
      joined d a.val.kind a.val.payload a.val.endTrim u
        c.val.kind c.val.payload c.val.startTrim v) := by
    apply ((Arc.cap (3*d+1)).map (fun k => mate d a.val.kind a.val.payload a.val.endTrim
      c.val.kind c.val.payload c.val.startTrim k)).iff
    intro t u v le _
    rw [Nat.min_comm]
    exact mate.iff le
  apply ((Arc.left (Spot.ends a L)).two (h.between (Spot.witness c ha hm hd pos)) And).iff
  intro t i j _ _
  constructor
  · rintro ⟨⟨x,k⟩,y,early,_,m,h⟩
    exact ⟨x,y,k,h,early,m⟩
  · rintro ⟨x,y,k,h,early,m⟩
    have w := (Spot.portion h).1
    exact ⟨⟨x,k⟩,y,early,Nat.le_of_add_right_le w,m,h⟩

theorem incoming : Probe (Incoming a L) := by
  have h : Arc (fun t i j => ∃ c, Joint c a L t i j) :=
    Arc.exists_of (Basis.listed d ha hm hd) (fun c => joint c a ha hm hd pos)
  apply h.before.probe.iff
  intro t i
  constructor
  · rintro ⟨_,j,_,k⟩
    exact ⟨j,k⟩
  · rintro ⟨j,c,x,y,k⟩
    exact ⟨k.2.1.long.2.1,j,Nat.le_of_lt (k.order pos),c,x,y,k⟩

theorem outgoing : Probe (Outgoing a L) := by
  have h : Arc (fun t i j => ∃ c, Joint a c L t i j) :=
    Arc.exists_of (Basis.listed d ha hm hd) (fun c => joint a c ha hm hd pos)
  apply h.after.probe.iff
  intro t i
  constructor
  · rintro ⟨_,j,_,_,k⟩
    exact ⟨j,k⟩
  · rintro ⟨j,c,x,y,k⟩
    exact ⟨k.1.long.2.1,j,Nat.le_of_lt (k.order pos),k.2.1.long.2.1,c,x,y,k⟩

theorem opening : Probe (Opening a L) := by
  apply ((Spot.ends a L).two (incoming a ha hm hd pos) (fun x y => x ∧ ¬y)).iff
  intro t i
  constructor
  · rintro ⟨⟨x,k⟩,w⟩
    refine ⟨x,k,?_⟩
    rintro ⟨⟨c,y,j⟩,q⟩
    exact w ⟨j,c,y,x,q⟩
  · rintro ⟨x,k,w⟩
    refine ⟨⟨x,k⟩,?_⟩
    rintro ⟨j,c,y,z,h⟩
    obtain ⟨rfl,_⟩ : z=x ∧ a=a := Spot.sameend h.2.1 k pos
    exact w ⟨_,h⟩

theorem single : Probe (Single a L) := by
  apply ((opening a ha hm hd pos).two (outgoing a ha hm hd pos) (fun x y => x ∧ ¬y)).iff
  intro t i
  constructor
  · rintro ⟨⟨x,k⟩,w⟩
    refine ⟨x,k,?_⟩
    rintro ⟨⟨c,y,j⟩,q⟩
    exact w ⟨j,c,x,y,q⟩
  · rintro ⟨x,k,w⟩
    refine ⟨⟨x,k⟩,?_⟩
    rintro ⟨j,c,z,y,h⟩
    obtain ⟨rfl,_⟩ : z=x ∧ a=a := Spot.sameend h.1 k.1 pos
    exact w ⟨_,h⟩

theorem hold : Arc (Hold a c L) := by
  apply (((Arc.left (single a ha hm hd pos)).two (Arc.delta 0)
    (fun x y => x ∧ y ∧ a=c)).two (joint a c ha hm hd pos) Or).iff
  intro t i j _ _
  constructor
  · rintro (⟨⟨x,k⟩,rfl,rfl⟩|⟨x,y,h⟩)
    · exact ⟨x,x,Or.inl ⟨k,rfl⟩⟩
    exact ⟨x,y,Or.inr h⟩
  · rintro ⟨x,y,⟨k,h⟩|m⟩
    · cases h;exact Or.inl ⟨⟨x,k⟩,rfl,rfl⟩
    exact Or.inr ⟨x,y,m⟩

end PortData

namespace PortRef
variable (L : Nat) (t : Incidence.Program α M V D b Aux d) (i j : Nat)
def Owned := ∃a c, PortData.Hold a c L t i j

variable {L}
variable (ha : Listed α) (hm : Listed M) (hd : Listed (Record D M V b Aux))
    (pos : 0<L)
include ha hm hd pos

theorem owned : Arc (Owned (D:=D) (M:=M) (α:=α) (d:=d) (b:=b) (V:=V) (Aux:=Aux) L) := by
  unfold Owned
  apply Arc.exists_of (Basis.listed d ha hm hd)
  intro a
  exact Arc.exists_of (Basis.listed d ha hm hd)
    (fun c => PortData.hold a c ha hm hd pos)

end PortRef
end
end GSH.Mixed.Cold
