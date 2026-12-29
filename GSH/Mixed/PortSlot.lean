module

public import GSH.Mixed.PortSigns
public import GSH.Mixed.Search

@[expose] public section

/-!
Reading the (possibly distant) partner of an opening.
Every active declaration still has its own raw lookup.
-/
set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Geom.Tape Avoider GSH.Incidence GSH.Mixed.PacketSpec
open scoped Classical
noncomputable section
variable {α M V Aux : Type} {p : Param} {U : GSH.Beacon.Tables p} {s d L b : Nat}
  {D : GSH.Beacon.Ports U s}


namespace PortRef
variable {t : Incidence.Program α M V D b Aux d}
  {a c z w : PortRef α M V D b Aux d}

variable {i j : Nat}

abbrev Pair (α M V : Type) (D : GSH.Beacon.Ports U s) (b : Nat) (Aux : Type) (d : Nat) :=
  PortRef α M V D b Aux d × PortRef α M V D b Aux d

def Occurs (L : Nat) (t : Incidence.Program α M V D b Aux d) (i : Nat)
    (x : Pair α M V D b Aux d) := x.1.Own x.2 L t ∧ x.1.output=i

def slot (L : Nat) (t : Incidence.Program α M V D b Aux d) (i : Nat) :=
  if h : ∃ x, Occurs L t i x then some h.choose else none

theorem slot_ok (h : slot L t i=some (a,c)) : a.Own c L t ∧ a.output=i := by
  unfold slot at h
  split at h
  · next yes =>
    have e := Option.some.inj h
    have k := yes.choose_spec
    rw [e] at k
    exact k
  contradiction

theorem Own.slot (h : a.Own c L t) (large : 3*d<L) :
    PortRef.slot L t a.output=some (a,c) := by
  unfold PortRef.slot
  split
  · next yes =>
    have m := yes.choose_spec
    obtain ⟨m,e⟩ := m
    have left := m.start.1.same h.start.1 (by omega) e
    rw [left] at m
    exact congrArg some (Prod.ext left (m.unique large h))
  · next no => exact (no ⟨(a,c),h,rfl⟩).elim

def folded (L : Nat) (t : Incidence.Program α M V D b Aux d) (i : Nat) :=
  (slot L t i).map (Prod.map norm norm)

theorem Owned.spots (h : Owned L t i j) :
    ∃ a c : PortRef α M V D b Aux d, a.Own c L t ∧ a.output=i ∧ c.output=j := by
  obtain ⟨a,c,x,y,m⟩ := h
  exact ⟨_,_,m,rfl,rfl⟩

theorem Own.owned (h : a.Own c L t) : Owned L t a.output c.output :=
  ⟨a.data,c.data,a.input,c.input,h⟩

theorem Owned.order (h : Owned L t i j) : i≤j ∧ j≤headAt t := by
  obtain ⟨a,c,k,rfl,rfl⟩ := h.spots
  exact ⟨k.order,k.end_known.long.2.1⟩

theorem Owned.unique {v : Nat} (h : Owned L t i j) (large : 3*d<L) (k : Owned L t i v) : v=j := by
  obtain ⟨_,_,m,rfl,rfl⟩ := h.spots
  obtain ⟨_,_,n,e,y⟩ := k.spots
  have e' := n.start.1.same m.start.1 (by omega) e
  rw [e'] at n
  exact y.symm.trans (congrArg output (n.unique large m))

theorem Own.folded (h : a.Own c L t) (large : 3*d<L) :
    PortRef.folded L t a.output=some (a.norm,c.norm) := by
  rw [PortRef.folded,h.slot large];rfl

theorem fold_ok (h : folded L t i=some (a,c)) :
    ∃ z w : PortRef α M V D b Aux d, z.Own w L t ∧ z.output=i ∧ z.norm=a ∧ w.norm=c := by
  obtain ⟨⟨z,w⟩,m,n⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨e,f⟩ := slot_ok m
  exact ⟨z,w,e,f,congrArg Prod.fst n,congrArg Prod.snd n⟩

theorem package (ha : Listed α) (hm : Listed M) (hd : Listed (Record D M V b Aux))
    (large : 3*d<L) : Marked (folded (α:=α) (M:=M) (V:=V) (D:=D) (b:=b) (Aux:=Aux) (d:=d) L) := by
  have pos : 0<L := by omega
  have f := finite (d:=d) ha hm hd pos
  have k := owned (d:=d) ha hm hd pos
  let g := fun x y : Option (PortRef α M V D b Aux d) =>
    x.bind (fun a => y.map (fun c => (a,c)))
  have r := f.left.two f.right g
  apply Marked.search k r
  intro t i u _
  cases u with
  | mk a c =>
    constructor
    · intro h
      obtain ⟨z,w,q,rfl,rfl,rfl⟩ := fold_ok h
      exact ⟨_,q.order,q.end_known.long.2.1,q.owned,
        by rw [q.start.1.norm pos,q.end_known.norm pos];rfl⟩
    · rintro ⟨j,_,_,h,e⟩
      obtain ⟨z,w,q,rfl,rfl⟩ := Owned.spots h
      rw [q.start.1.norm pos,q.end_known.norm pos] at e
      exact (q.folded large).trans e

end PortRef
end
end GSH.Mixed.Cold
