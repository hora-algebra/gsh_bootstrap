module

public import GSH.PortQueue.Expect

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

namespace Queue

theorem heldAt (u₀ : Start p M V) {x y : Int} (e : x%U.total=y%U.total) :
    u₀.held x=u₀.held y := by
  have sign : (-x)%U.total=(-y)%U.total := by
    simpa only [Int.zero_sub] using congr_sub (x:=0) rfl e
  simp only [Start.held,Row.shift,Archive.shift_eq (U:=U) _ sign]

theorem previousMessage (U : Tables p) (u₀ : Start p M V) :
    Marked (fun (_ : Journal A M (Record D M V b Aux) g.d) i => startMessage u₀ i) := by
  apply ((Marked.position U.pos).map (fun i => Message.old (u₀.held i))).congr
  intro _ i
  rw [heldAt u₀ (Int.emod_emod (i:Int) U.total)]

variable {v₀ : Journal A M (Record D M V b Aux) g.d → Nat → Message p}

theorem windowArc (F : Almanac T R s C L (Record D M V b Aux)) (d : EarlierOrder p M V)
    (caller : Marked v₀) :
    Arc (fun w i q => Almanac.permitted L w ∧ window F w q i (v₀ w i) d) := by
  have person := caller.left.two (Marked.position U.pos).right
    (fun v q => v.present ∧ v.life=d.life.val ∧ (Archive.localField q v.row).row=d.sender)
  apply ((F.recorded.clock_age d.start.val).two person And).iff
  intro w i q _ _
  simp only [Archive.local_eq,window]
  constructor
  · rintro ⟨⟨ok,age⟩,live,life,ref⟩
    exact ⟨ok,live,age,life,ref⟩
  rintro ⟨ok,live,age,life,ref⟩
  exact ⟨⟨ok,age⟩,live,life,ref⟩

theorem incomingArc (E : Ledger F) (u₀ : Start p M V) (d : EarlierOrder p M V) :
    Arc (fun w r q => Almanac.permitted L w ∧ incoming E w r q u₀ d) := by
  have wait := windowArc F d (previousMessage (A:=A) (M:=M) (V:=V) (g:=g)
    (b:=b) (Aux:=Aux) (D:=D) U u₀)
  apply (wait.two (signs E d)
    (fun u v => d.role=.old ∧ u ∧ d.start=d.finish ∧ v)).iff
  intro w r q _ _
  constructor
  · rintro ⟨old,⟨ok,age⟩,s,_,h⟩
    exact ⟨ok,old,age,s,h⟩
  rintro ⟨ok,old,age,s,h⟩
  exact ⟨old,⟨ok,age⟩,s,ok,h⟩

end Queue

end
end GSH.Mixed.Cold

