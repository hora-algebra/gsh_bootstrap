module

public import GSH.PortQueue.Guarded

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
variable {u₀ : Start p M V} {σ : Echo U} {h : Replacement p}
    {d₀ : EarlierOrder p M V} {i₀ k₀ : Nat}

namespace EchoTable
variable {g₀ : Journal A M (Record D M V b Aux) g.d → Nat → Nat → Prop}

theorem earlyArc (E : Ledger F) (σ : Echo U) (more : Arc g₀) :
    Arc (fun w i q => Almanac.permitted L w ∧
      ∃ a c : PortRef A M V D b Aux g.d, a.output=i ∧ Early E w q a c σ ∧ g₀ w c.output q) := by
  have opening := E.pilot.regular.two (F.marked_past E.radius) And
  have closing := (F.recorded.blocks (E.times.near+1)).two
    ((localArc F E.radius).two ((laterArc F E.radius σ).two more And) And) And
  apply (opening.left.two (F.spots.between closing) And).iff
  intro w i q _ _
  constructor
  · rintro ⟨⟨pilot,past⟩,k,_,late,owned,⟨ok,far⟩,loc,after,g⟩
    obtain ⟨a,c,e,rfl,rfl⟩ := PortRef.Owned.spots owned
    exact ⟨ok,a,c,rfl,⟨e,by omega,pilot,(F.test_past _ ok e).mp past,
      (localOk ok e).mp loc,(laterOk ok e late).mp after⟩,g⟩
  rintro ⟨ok,a,c,rfl,h,g⟩
  have late := Nat.le_of_lt h.order
  obtain ⟨e,far,pilot,past,loc,after⟩ := h
  exact ⟨⟨pilot,(F.test_past _ ok e).mpr past⟩,_,e.order,late,e.owned,⟨ok,by omega⟩,
    (localOk ok e).mpr loc,(laterOk ok e late).mpr after,g⟩

theorem available (E : Ledger F) (σ : Echo U) :
    Arc (fun w i q => Almanac.permitted L w ∧
      ∃ a c : PortRef A M V D b Aux g.d, a.output=i ∧ Early E w q a c σ) := by
  apply (earlyArc E σ (Arc.positive.map (fun _ => True))).iff
  intro w i q _ _
  simp only [and_true]

end EchoTable

namespace Queue

theorem near (F : Almanac T R s C L (Record D M V b Aux)) (m l : Nat) :
    Arc (fun w i q => Almanac.permitted L w ∧
      block (F.changed w) i+m≤block (F.changed w) q+l) := by
  apply (F.recorded.blocks (m-l)).iff
  intro w i q early _
  have le : block (F.changed w) i≤block (F.changed w) q := (F.changed w).label_mono early
  exact and_congr Iff.rfl (by omega)

theorem vetoArc (E : Ledger F) (σ : Echo U) (d : EarlierOrder p M V) :
    Arc (fun w r q => Almanac.permitted L w ∧ veto E w r q σ d) := by
  have start := near F d.start.val E.times.near
  have close := EchoTable.earlyArc E σ (F.recorded.near (E.times.near+d.start.val))
  apply (((Arc.positive.map (fun _ => True)).between (start.two close And)).map
    (fun h => d.role=.visit ∧ h)).iff
  intro w r q _ _
  constructor
  · rintro ⟨role,_,early,_,_,⟨ok,low⟩,_,a,c,rfl,e,_,high⟩
    exact ⟨ok,role,_,_,early,e,low,high⟩
  rintro ⟨ok,role,a,c,early,e,low,high⟩
  exact ⟨role,_,early,Nat.le_trans e.1.order (Nat.le_of_lt e.order),trivial,
    ⟨ok,low⟩,ok,_,_,rfl,e,ok,high⟩

end Queue

end
end GSH.Mixed.Cold

