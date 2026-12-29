module

public import GSH.Mixed.Vision

@[expose] public section

/-!
A finite representative can replace every low record in every
ordinary comparison, detector name and weak sign. In addition
the relations hold after any common change of origin.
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

variable {δ : Int}

structure Same (δ : Int) (a c : PortRef α M V D b Aux d) : Prop where
  data : a.data=c.data
  left : EqAt U δ a.left c.left
  right : EqAt U δ a.right c.right

def blend (a c : PortRef α M V D b Aux d) : D.Item :=
  if a.kind.left then
    if c.kind.right then a.saved.pair c.saved a.left c.right
    else a.saved.singleU a.left c.right
  else c.saved.singleV a.left c.right

theorem Own.blend (h : a.Own c L t) (pos : 0<L) : a.item c=a.blend c := by
  unfold PortRef.blend item
  rcases h with ⟨_,rfl⟩|k
  · rw [ite_eq_left rfl];rfl
  rw [ite_eq_right (Nat.ne_of_lt (k.order pos)),ite_eq_left k.roles.1,ite_eq_left k.roles.2.2.2]

def row (a : PortRef α M V D b Aux d) := a.saved.row a.kind a.right
def column (a : PortRef α M V D b Aux d) := a.saved.column a.kind a.left
def back (a : PortRef α M V D b Aux d) := a.saved.back a.kind a.right
def ahead (a : PortRef α M V D b Aux d) := a.saved.ahead a.kind a.left

namespace Same
variable (h : Same δ a c)
include h
theorem saved : a.saved=c.saved := congrArg (fun d => d.val.payload) h.data
theorem kind : a.kind=c.kind := congrArg (fun d => d.val.kind) h.data

theorem past : WAt U δ a.back c.back := by
  rw [back,back,h.saved,h.kind]
  exact h.right.past _ _

theorem future : EAt U δ a.ahead c.ahead := by
  rw [ahead,ahead,h.saved,h.kind]
  exact h.left.ahead _ _

theorem row : RowsAt U δ a.row c.row := by
  rw [PortRef.row,PortRef.row,h.saved,h.kind]
  exact h.right.finish _ _

theorem column : ColumnsAt U δ a.column c.column := by
  rw [PortRef.column,PortRef.column,h.saved,h.kind]
  exact h.left.start _ _

theorem signs (k : Same δ z w) :
    GSH.Beacon.Signed U a.row z.column ↔ GSH.Beacon.Signed U c.row w.column :=
  same_signed h.row k.column

theorem recipe (k : Same δ z w) :
    ItemAt U δ (a.blend z).goal (c.blend w).goal ∧
    (a.blend z).onLeft=(c.blend w).onLeft ∧
    (a.blend z).onRight=(c.blend w).onRight := by
  rw [blend,blend,h.saved,h.kind,k.saved,k.kind]
  split
  · split
    · exact ⟨h.left.pair k.right _ _,rfl,rfl⟩
    exact ⟨.first h.left (k.right.sub (span c.saved.y)) _,rfl,rfl⟩
  exact ⟨.last k.right (h.left.add (span w.saved.x)) _ _,rfl,rfl⟩

theorem target (k : Same δ z w) :
    ItemAt U δ (a.blend z).goal (c.blend w).goal := (h.recipe k).1

end Same

def norm (a : PortRef α M V D b Aux d) : PortRef α M V D b Aux d :=
  ⟨a.data,((a.input:Int)%U.total).toNat,((a.output:Int)%U.total).toNat⟩

theorem norm_ok (a : PortRef α M V D b Aux d) : Same 0 a a.norm := by
  have e (j : Nat) : EqAt U 0 (j:Int) (((j:Int)%U.total).toNat:Int) := by
    rw [EqAt.zero,Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.ne_of_gt U.pos)),Int.emod_emod]
  exact ⟨rfl,(e a.input).sub _,(e a.output).add _⟩

def normalized (L : Nat) (t : Incidence.Program α M V D b Aux d) (j : Nat) :=
  (lookup L t j).map norm

theorem Known.norm (h : a.Known L t) (pos : 0<L) :
    normalized L t a.output=some a.norm := by rw [normalized,h.lookup pos];rfl

theorem reads_norm {j : Nat} (h : normalized L t j=some c) :
    ∃ a : PortRef α M V D b Aux d, a.Known L t ∧ a.output=j ∧ a.norm=c := by
  obtain ⟨a,m,n⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨k,l⟩ := lookup_known m
  exact ⟨a,k,l,n⟩

variable (ha : Listed α) (hm : Listed M) (hd : Listed (Record D M V b Aux))
    (pos : 0<L)
include ha hm hd pos

theorem finite : Marked (normalized (α:=α) (M:=M) (V:=V) (D:=D) (b:=b) (Aux:=Aux) (d:=d) L) := by
  let F (r : Surface α M V D b Aux d) := PortRef.mk r.1 r.2.1.toNat r.2.2.toNat
  have h := (exposed (d:=d) ha hm hd pos).map (fun x => x.map F)
  simp only [PortRef.display,Option.map_map] at h
  exact h

end PortRef
end
end GSH.Mixed.Cold
