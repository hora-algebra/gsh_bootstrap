module

public import GSH.PortQueue.Window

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

theorem close_arc (E : Ledger F) :
    Arc (fun w i j => E.closeAt w i=j) := by
  have high := E.marked.left.two Arc.positive (fun m less => ¬m.isSlot ∧ ¬less)
  apply (E.arc_slot.two high Or).iff
  intro w i j lo _
  by_cases slot : (E.announce w i).isSlot
  · simp [slot]
  rw [E.plain slot]
  simp only [slot,false_and,not_false_eq_true,true_and,false_or]
  omega

def tailStarts (E : Ledger F) (w : Journal A M (Record D M V b Aux) g.d)
    (q i : Nat) (d : EarlierOrder p M V) :=
  E.closeAt w i≤q ∧
    block (F.changed w) (E.closeAt w i)+d.finish.val=block (F.changed w) q ∧
    signed E w q (E.closeAt w i) d

theorem tail_arc (E : Ledger F) (d : EarlierOrder p M V) :
    Arc (fun w i q => Almanac.permitted L w ∧ tailStarts E w q i d) := by
  apply ((close_arc E).between
    ((F.recorded.clock_age d.finish.val).two (signs E d) And)).iff
  intro w i q le bound
  constructor
  · rintro ⟨_,_,close,rfl,⟨ok,age⟩,_,pass⟩
    exact ⟨ok,close,age,pass⟩
  rintro ⟨ok,close,age,pass⟩
  exact ⟨_,(E.range (Nat.le_trans le bound)).1,close,rfl,⟨ok,age⟩,ok,pass⟩

def accepts (E : Ledger F) (w : Journal A M (Record D M V b Aux) g.d)
    (q i : Nat) (σ : Echo U) (d : EarlierOrder p M V) :=
  i<q ∧ kind (E.announce w i)=d.role ∧
    window F w q i (E.announce w i) d ∧
    ((E.announce w i).isSlot → ∃ a c : PortRef A M V D b Aux g.d,
      a.output=i ∧ EchoTable.Early E w q a c σ) ∧
    block (F.changed w) (E.closeAt w i)+d.finish.val=block (F.changed w) q ∧
    signed E w q (E.closeAt w i) d

theorem accepts_close (ok : Almanac.permitted L w)
    (h : accepts E w q i σ d₀) : E.closeAt w i≤q := by
  by_cases s : (E.announce w i).isSlot
  · obtain ⟨a,c,rfl,k⟩ := h.2.2.2.1 s
    rw [(E.low_at ok k.1).2]
    exact Nat.le_of_lt k.order
  rw [E.plain s]
  exact Nat.le_of_lt h.1

theorem accept_arc (E : Ledger F) (σ : Echo U) (d : EarlierOrder p M V) :
    Arc (fun w i q => Almanac.permitted L w ∧ accepts E w q i σ d) := by
  have pre := E.marked.left.two (EchoTable.available E σ)
    (fun u v => kind u=d.role ∧ (u.isSlot → v))
  have body := (windowArc F d E.marked).two (tail_arc E d) And
  apply (Arc.positive.two (pre.two body And) And).iff
  intro w i q _ _
  constructor
  · rintro ⟨lt,⟨role,early⟩,⟨ok,age⟩,_,_,finish,sign⟩
    exact ⟨ok,lt,role,age,fun h => (early h).2,finish,sign⟩
  rintro ⟨ok,h⟩
  have close := accepts_close ok h
  obtain ⟨lt,role,age,early,finish,sign⟩ := h
  exact ⟨lt,⟨role,fun u => ⟨ok,early u⟩⟩,⟨ok,age⟩,ok,close,finish,sign⟩

theorem grouped :
    opening E w r q i u₀ σ d₀ ↔
      Archive.allows E u₀.past w r i (E.announce w i) ∧ accepts E w q i σ d₀ := by
  constructor
  · rintro ⟨lt,role,age,pass,early,finish,sign⟩
    exact ⟨pass,lt,role,age,early,finish,sign⟩
  rintro ⟨pass,lt,role,age,early,finish,sign⟩
  exact ⟨lt,role,age,pass,early,finish,sign⟩

end Queue

end
end GSH.Mixed.Cold

