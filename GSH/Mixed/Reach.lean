module

public import GSH.Mixed.Message

@[expose] public section

/-! Reach and end position of each occupied opening. -/
set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Geom.Tape Avoider GSH.Recall
open scoped Classical
noncomputable section
variable {α β M D V : Type} {d L : Nat} {g : RawScale} {s : GSH.Sites.Scale}

open GSH.Incidence GSH.Mixed.PacketSpec
variable {p : Param} {U : GSH.Beacon.Tables p} {n b : Nat}
  {D₀ : GSH.Beacon.Ports U n} {Aux : Type}
  {T : Action α M V} {R : Raw α g} {C : Code α M}
  {F : Almanac T R s C L (Record D₀ M V b Aux)}
  {w v : Journal α M (Record D₀ M V b Aux) g.d}
  {a c z : PortRef α M V D₀ b Aux g.d}
  {i j k q r m : Nat}

open Almanac
namespace Ledger
variable (E : Ledger F)


theorem owns (h : (E.announce w i).isSlot) :
    permitted L w ∧ PortRef.Owned L (Journal.erase w) i (E.closeAt w i) := by
  obtain ⟨ok,_,u⟩ := E.slot.mp h
  obtain ⟨a,c,r,rfl,_⟩ := PortRef.Owned.spots u
  rw [(E.low_at ok r).2]
  exact ⟨ok,r.owned⟩

theorem nonempty (h : (E.announce w i).isSlot) : (E.announce w i).present := by
  obtain ⟨ok,_,u⟩ := E.slot.mp h
  obtain ⟨a,c,r,rfl,_⟩ := PortRef.Owned.spots u
  rw [(E.low_at ok r).1]
  trivial

theorem apart (l : i<j) (a : (E.announce w i).isSlot) (c : (E.announce w j).isSlot) :
    E.closeAt w i<j := by
  obtain ⟨_,u⟩ := E.owns a
  obtain ⟨_,z⟩ := E.owns c
  obtain ⟨x,y,e,rfl,m⟩ := PortRef.Owned.spots u
  obtain ⟨x',y',r,rfl,_⟩ := PortRef.Owned.spots z
  rw [←m]
  exact e.apart F.opening_size r.start l

theorem plain (h : ¬(E.announce w i).isSlot) : E.closeAt w i=i := by
  unfold closeAt
  split
  · next ok =>
    cases e : PortRef.slot L (Journal.erase w) i with
    | none => rfl
    | some t =>
      obtain ⟨x,y⟩ := t
      obtain ⟨u,rfl⟩ := PortRef.slot_ok e
      exact (h (E.slot.mpr ⟨ok,_,u.owned⟩)).elim
  rfl

theorem range (b : i≤headAt w) :
    i≤E.closeAt w i ∧ E.closeAt w i≤headAt w := by
  by_cases h : (E.announce w i).isSlot
  · have z := PortRef.Owned.order (E.owns h).2
    rw [Journal.erase_head] at z
    exact z
  rw [E.plain h]
  exact ⟨Nat.le_refl _,b⟩

theorem visit (h : ¬(E.announce w i).isSlot) :
    (E.announce w i).present ↔ permitted L w ∧ Attend (F.changed w) i := by
  constructor
  · intro h'
    by_cases ok : permitted L w
    · cases e : PortRef.folded L (Journal.erase w) i with
      | none =>
        by_cases k : Attend (F.changed w) i
        · exact ⟨ok,k⟩
        simp only [announce,ok,ite_true,e,k,ite_false] at h'
        exact False.elim h'
      | some pair =>
        obtain ⟨x,y⟩ := pair
        obtain ⟨x',y',k,rfl,_⟩ := PortRef.fold_ok e
        exact (h (E.slot.mpr ⟨ok,_,k.owned⟩)).elim
    simp only [announce,ok,ite_false] at h'
    exact False.elim h'
  rintro ⟨ok,v⟩
  rw [E.high_at ok v]
  trivial

theorem quiet (h : ¬(E.announce w i).isSlot) (n : ¬Attend (F.changed w) i) :
    E.announce w i=Message.absent p := by
  by_cases ok : permitted L w
  · cases e : PortRef.folded L (Journal.erase w) i with
    | none => simp only [announce,ok,ite_true,e,n,ite_false]
    | some pair =>
      obtain ⟨x,y⟩ := pair
      obtain ⟨x',y',k,rfl,_⟩ := PortRef.fold_ok e
      exact (h (E.slot.mpr ⟨ok,_,k.owned⟩)).elim
  simp only [announce,ok,ite_false]

theorem arc_slot :
    Arc (fun w i j => (E.announce w i).isSlot ∧ E.closeAt w i=j) := by
  have a := (E.marked.map Message.isSlot).left
  apply (a.two F.spots And).iff
  intro w i j _ _
  exact ⟨fun ⟨k,l⟩ => ⟨k,((E.owns k).2.unique F.opening_size l).symm⟩,
    fun ⟨k,l⟩ => ⟨k,l ▸ (E.owns k).2⟩⟩

end Ledger
end
end GSH.Mixed.Cold
