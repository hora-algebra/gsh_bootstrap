module

public import GSH.PortQueue.Dispatch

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

theorem presentArc (J : Dispatching F) (E : Ledger F)
    (u₀ : Start p M V) (σ : Echo U) (d : EarlierOrder p M V) :
    Arc (fun w r q => Almanac.permitted L w ∧ table J E w r q u₀ σ d) := by
  have old := (incomingArc E u₀ d).two ((countArc F d).map (fun f => f u₀.ticket)) And
  have fresh := (Archive.arcAllowed E u₀.past).between
    ((accept_arc E σ d).two (dispatchArc J d) And)
  apply ((old.two fresh Or).two (vetoArc E σ d) (fun body bad => body ∧ ¬bad)).iff
  intro w r q le _
  constructor
  · rintro ⟨(⟨⟨ok,earlier⟩,_,o,offered,tally⟩|⟨i,lo,_,⟨ok,archive⟩,⟨_,e⟩,
        k,ord,hi,_,o,offered,tally⟩),no⟩
    · exact ⟨ok,r,r,o,Nat.le_refl _,Nat.le_refl _,le,tally,fun bad => no ⟨ok,bad⟩,
        .inr ⟨earlier,rfl,rfl,offered⟩⟩
    exact ⟨ok,i,k,o,lo,ord,hi,tally,fun bad => no ⟨ok,bad⟩,
      .inl ⟨grouped.mpr ⟨archive,e⟩,offered⟩⟩
  rintro ⟨ok,i,k,o,lo,ord,hi,tally,no,(⟨yes,offered⟩|⟨earlier,rfl,rfl,offered⟩)⟩
  · obtain ⟨allow,e⟩ := grouped.mp yes
    exact ⟨.inr ⟨i,lo,Nat.le_trans ord hi,⟨ok,allow⟩,⟨ok,e⟩,k,ord,hi,ok,o,offered,tally⟩,
      fun bad => no bad.2⟩
  exact ⟨.inl ⟨⟨ok,earlier⟩,ok,o,offered,tally⟩,fun bad => no bad.2⟩

theorem record (J : Dispatching F) (E : Ledger F) (hv : Listed V) :
    Arc (fun w r q (u : Start p M V) (σ : Echo U) (d : EarlierOrder p M V) =>
      Almanac.permitted L w ∧ table J E w r q u σ d) := by
  apply Arc.families (Start.listed p F.hm hv)
  intro u
  have echo : Listed (Echo U) := GSH.Stages.listed_pi (Listed.fin _) (fun _ => U.listed)
  apply Arc.families echo
  intro σ
  apply Arc.families (EarlierOrder.listed p F.hm hv)
  intro d
  exact presentArc J E u σ d

end Queue

end
end GSH.Mixed.Cold

