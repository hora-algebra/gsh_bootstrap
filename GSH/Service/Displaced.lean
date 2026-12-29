module

public import GSH.Service.Exposure

@[expose] public section

/-! The data at a low output use a finite number of displacements.
The letter gap of the output itself can be arbitrarily large. -/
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
namespace Almanac
variable (F : Almanac T R s C L (Record D M V b Aux)) (S : Station K P)
    {t t' : Incidence.Program A M V D b Aux g.d} {i j a : Nat}
    {m : PortRef A M V D b Aux g.d}

theorem u_marked : Marked (F.uData S) := by
  let X := PortData A M V D b Aux g.d
  let read := fun t i (x : Option X) =>
    Marked.relative F.seam ((x.map PortData.displacement).getD 0) t i
  have seen : Marked read := Marked.families (Basis.listed _ F.ha F.hm F.hd).opt
    (fun _ => F.seam_marked.relative_marked _)
  apply (F.closed_marked.two seen (fun x r =>
    if ∃ a, x=some a ∧ PortData.allowed a then (r x).bind (East.read S) else none)).congr
  intro t i
  simp only [uData,uTest,read,uDisplacement]
  by_cases allowed : ∃ a, closedAt (L:=L) t i=some a ∧ PortData.allowed a <;>
    simp only [allowed,ite_true,ite_false]

theorem closed_known (h : m.Known L t) (l : 0<L) :
    closedAt (L:=L) t m.output=some m.data := by
  rw [closedAt,h.lookup l];rfl

theorem displace_known (h : m.Known L t) (l : 0<L) :
    uDisplacement (L:=L) t m.output=PortData.displacement m.data := by
  rw [uDisplacement,closed_known h l];rfl

theorem data_known (h : m.Known L t) (ok : PortData.allowed m.data)
    (lo : 0≤m.saved.atU m.right) (hi : m.saved.atU m.right≤headAt t) :
    F.uData S t m.output=East.read S (F.seam t (m.saved.atU m.right).toNat) := by
  have l : uTest (L:=L) t m.output := ⟨_,closed_known h F.length_pos,ok⟩
  rw [uData,ite_eq_left l,displace_known h F.length_pos,Marked.relative,
    ←m.representative,ite_eq_left ⟨lo,hi⟩]
  rfl

theorem data_possible (h : F.uData S t i≠none) :
    uTest (L:=L) t i ∧ 0≤(i:Int)+uDisplacement (L:=L) t i ∧
      (i:Int)+uDisplacement (L:=L) t i≤headAt t := by
  rw [uData] at h
  split at h
  next e =>
    rw [Marked.relative] at h
    split at h
    next yes => exact ⟨e,yes⟩
    exact (h rfl).elim
  contradiction

theorem shift_bound (t : Incidence.Program A M V D b Aux g.d) (i : Nat) :
    -(b:Int)≤uDisplacement (L:=L) t i ∧ uDisplacement (L:=L) t i≤3*(g.d:Int) := by
  unfold uDisplacement
  cases closedAt (L:=L) t i with
  | none => simp;omega
  | some x => exact PortData.range x

end Almanac
end
end GSH.Mixed.Cold
