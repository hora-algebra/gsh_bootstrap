module

public import GSH.PortIssue.Issue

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
namespace Dossier
variable {S S₁ : RegisterState A M V D b Aux g.d}


variable (S)
def portAt (t : Incidence.Program A M V D b Aux g.d)
    (a : PortRef A M V D b Aux g.d) := localAt S.past t a.output

variable {S}

theorem write_erase (S : RegisterState A M V D b Aux g.d)
    (t : Incidence.Program A M V D b Aux g.d) : erase (S.script t)=erase S.past++t := by
  simp only [script,attach,erase_add,returns]

theorem Arrived.local (e : Arrived J E S t) (lo : S.first≤q) :
    index (erase (S.script t)) q=(erase S.past).length+localAt S.past t q := by
  rw [write_erase,localAt]
  change headAt S.past≤q at lo
  rcases Nat.eq_or_lt_of_le lo with atStart | later
  · rw [←atStart,Nat.sub_self,index_zero,←erase_head S.past,e.canonical.index_eq]
    exact (Nat.add_zero _).symm
  rw [index_later (by rw [erase_head];exact later),erase_head]

theorem Arrived.port (e : Arrived J E S t) (a0 : a.Known L (erase (S.script t)))
    (early : S.first≤a.output) :
    FirstGap t (S.portAt t a) ∧ S.position t (S.portAt t a)=a.output ∧ S.portAt t a<t.length := by
  have early' : headAt S.past≤a.output := early
  have high : a.output≤headAt (attach S.past t) := by
    rw [←erase_head]
    exact a0.long.2.1
  obtain ⟨q,w⟩ := receives early' high
  refine ⟨q,w,?_⟩
  have out := a0.canonical
  rw [e.local early,write_erase,List.length_append] at out
  exact Nat.lt_of_add_lt_add_left out

theorem Waiting.script (e : Waiting J E u y S x) :
    erase (S.script (x++y))=u++y := by
  rw [write_erase,←List.append_assoc,e.place]

theorem Waiting.head (e : Waiting J E u y S x) :
    S.position (x++y) x.length=headAt u := by
  rw [position,Journal.cut,←e.place,head_advance,erase_head]

end Dossier
end
end GSH.Mixed.Cold

