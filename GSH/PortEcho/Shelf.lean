module

public import GSH.PortEcho.Signs

@[expose] public section

set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Geom.Tape Avoider GSH.Recall GSH.Incidence GSH.Mixed.PacketSpec
open scoped Classical
noncomputable section
variable {A M V Aux : Type} {g : RawScale} {R : Raw A g}
    {C : Code A M} {s : GSH.Sites.Scale} {L n b : Nat}
    {p : Param} {U : GSH.Beacon.Tables p} {D : GSH.Beacon.Ports U n}
    {T : Action A M V}
    {F : Almanac T R s C L (Record D M V b Aux)}
    {J : Dispatching F} {E : Ledger F}
    {a c z : PortRef A M V D b Aux g.d}
    {t t' x y v u : Incidence.Program A M V D b Aux g.d}
    {w : Journal A M (Record D M V b Aux) g.d}
    {i j k l m r q : Nat}
    {d : Bid p M V} {o : Ticket p M V}

open Journal Hot

open GSH.Beacon
open Mix.Residues

namespace Archive
theorem shift_eq (x : Position p) {a b : Int} (eq : a%U.total=b%U.total) :
    x.shift a=x.shift b := by
  apply Position.ext
  rw [Position.shifted U.channel,Position.shifted U.channel]
  simp only [Forecast.Table.shift,Channels.table,Forecast.Address.mk.injEq]
  exact ⟨congr_sub rfl (down eq (orders U).1),congr_sub rfl (down eq (orders U).2.1),
    congr_sub rfl (down eq (orders U).2.2)⟩

theorem emit_eq (f : Field p) (a b : Int) :
    moved (a%U.total) (b%U.total) f=moved a b f := by
  simp only [moved,Row.shift]
  rw [shift_eq _ (congr_sub (Int.emod_emod _ U.total) (Int.emod_emod _ _))]

theorem local_eq (U : Tables p) (r : Beacon.Past p) (a : Int) :
    localField (a%U.total) r=localField a r := by
  unfold localField
  rw [shift_eq _ (Int.emod_emod _ U.total)]

theorem deposited_arc (F : Almanac T R s C L (Record D M V b Aux))
    (h : Replacement p) (e : Nat) (f : Field p) :
    Arc (fun w i j => Almanac.permitted L w ∧
      ∃ k v, retained h k v ∧ k+(block (F.changed w) j-block (F.changed w) i)=e ∧
        moved i j v=f) := by
  have old := ((F.recorded.near e).two
    (F.recorded.attended.including F.recorded.symbols e) Prod.mk).two
    ((Marked.position U.pos).left.two (Marked.position U.pos).right Prod.mk)
    (fun age xy => age.1 ∧ ∃ k v, retained h k v ∧ k+age.2=e ∧ moved xy.1 xy.2 v=f)
  apply old.iff
  intro w i j order _
  have move : block (F.changed w) i≤block (F.changed w) j := (F.changed w).label_mono order
  by_cases ok : Almanac.permitted L w
  · rw [block_measured ok F.changed j,block_measured ok F.changed i]
    simp only [ok,true_and,emit_eq]
    constructor
    · rintro ⟨le,k,v,hold,age,hv⟩
      exact ⟨k,v,hold,by omega,hv⟩
    rintro ⟨k,v,hold,age,hv⟩
    exact ⟨by omega,k,v,hold,by omega,hv⟩
  simp [ok]

end Archive

end
end GSH.Mixed.Cold

