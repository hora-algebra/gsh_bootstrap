module

public import GSH.Mixed.LowRead
public import GSH.Mixed.Retro

@[expose] public section

/-!
A nonempty output at a marked gap determines a unique frame.
The descriptor and both residues are observable. Full integer
positions are semantic data only.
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


def lookup (L : Nat) (t : Incidence.Program α M V D b Aux d) (j : Nat) :=
  if h : ∃ a : PortRef α M V D b Aux d, a.Known L t ∧ a.output=j then some h.choose
  else none

variable {j : Nat}

theorem lookup_known (h : lookup L t j=some a) : a.Known L t ∧ a.output=j := by
  unfold lookup at h
  split at h
  · next yes =>
    have := Option.some.inj h
    subst a;exact yes.choose_spec
  contradiction

theorem Known.lookup (h : a.Known L t) (pos : 0<L) :
    PortRef.lookup L t a.output=some a := by
  unfold PortRef.lookup
  split
  · next yes =>
    obtain ⟨k,w⟩ := yes.choose_spec
    exact congrArg some (k.same h pos w)
  · next no => exact (no ⟨a,h,rfl⟩).elim

abbrev Surface (α M V : Type) (D : GSH.Beacon.Ports U s) (b : Nat) (Aux : Type) (d : Nat) :=
  PortData α M V D b Aux d × Int × Int

def view (a : PortRef α M V D b Aux d) : Surface α M V D b Aux d :=
  (a.data,(a.input:Int)%U.total,(a.output:Int)%U.total)

def display (L : Nat) (t : Incidence.Program α M V D b Aux d) (j : Nat) :=
  (lookup L t j).map view


theorem Known.display (h : a.Known L t) (pos : 0<L) :
    PortRef.display L t a.output=some a.view := by
  rw [PortRef.display,h.lookup pos];rfl

theorem displayed {y : Surface α M V D b Aux d}
    (h : display L t j=some y) :
    ∃ a : PortRef α M V D b Aux d, a.Known L t ∧ a.output=j ∧ a.view=y := by
  obtain ⟨a,k,w⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨l,e⟩ := lookup_known k
  exact ⟨a,l,e,w⟩

variable (ha : Listed α) (hm : Listed M) (hd : Listed (Record D M V b Aux))
    (pos : 0<L)
include ha hm hd pos

theorem read_data :
    Marked (fun (t : Incidence.Program α M V D b Aux d) j => (lookup L t j).map data) := by
  apply Marked.partialMap (Basis.listed d ha hm hd)
  intro y
  apply (Spot.ends y L).current.iff
  intro t j _
  constructor
  · rintro ⟨i,k⟩
    have h : (PortRef.mk y i j).Known L t := k
    exact Option.map_eq_some_iff.mpr ⟨_,h.lookup pos,rfl⟩
  intro e
  obtain ⟨a,q,rfl⟩ := Option.map_eq_some_iff.mp e
  obtain ⟨k,rfl⟩ := lookup_known q
  exact ⟨_,k⟩

theorem read_input :
    Marked (fun (t : Incidence.Program α M V D b Aux d) j =>
        (lookup L t j).map (fun a => (a.input:Int)%U.total)) := by
  have w : Arc (fun (t : Incidence.Program α M V D b Aux d) i j => ∃ a, Spot L t i j a) :=
    Arc.exists_of (Basis.listed d ha hm hd) (fun a => Spot.witness a ha hm hd pos)
  apply Marked.retro w (Marked.position U.pos).left
  intro t j y _
  constructor
  · intro e
    obtain ⟨a,q,rfl⟩ := Option.map_eq_some_iff.mp e
    obtain ⟨k,rfl⟩ := lookup_known q
    exact ⟨_,Nat.le_of_add_right_le k.long.1,⟨_,k⟩,rfl⟩
  rintro ⟨i,_,⟨a,k⟩,rfl⟩
  have h : (PortRef.mk a i j).Known L t := k
  exact Option.map_eq_some_iff.mpr ⟨_,h.lookup pos,rfl⟩

theorem exposed : Marked (display (α:=α) (M:=M) (V:=V) (D:=D) (b:=b) (Aux:=Aux) (d:=d) L) := by
  apply (((read_data (d:=d) ha hm hd pos).two (read_input ha hm hd pos) Prod.mk).two
      (Marked.position U.pos) (fun p z =>
        p.1.bind fun a => p.2.map (fun x => (a,x,z)))).by_equal (q:=display L)
  intro t i v j _ _ eq
  have same (u : Incidence.Program α M V D b Aux d) (n : Nat) :
      ((lookup L u n).map data).bind (fun a =>
        ((lookup L u n).map (fun a => (a.input:Int)%U.total)).map
           (fun x => (a,x,(n:Int)%U.total)))=display L u n := by
    unfold display
    cases h : lookup L u n with
    | none => rfl
    | some x =>
      have e := (lookup_known h).2
      simp only [view,e,Option.map_some,Option.bind_some]
  exact (same t i).symm.trans (eq.trans (same v j))

end PortRef
end
end GSH.Mixed.Cold
