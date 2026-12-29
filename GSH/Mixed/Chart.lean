module

public import GSH.Mixed.Axes

@[expose] public section

/-!
Symbol-step chronology. An old reminder challenges the present
episode only through its prescribed remaining lifetime. At all
other keys there is a unique chance to announce an occupied
slot or an ordinary high visit. All earlier tests apply before
one examines the corresponding application.
-/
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

open Journal
variable {t x y z : Incidence.Program α M V D₀ b Aux g.d}


section
variable (w : Journal α M (Record D₀ M V b Aux) g.d)
  (t : Incidence.Program α M V D₀ b Aux g.d)

def beat (_ : Ledger F) (i : Nat) :=
  if permitted L (attach w t) then block (F.changed (attach w t)) (point w t i) else 0

def signal (i : Nat) : Message p :=
  if FirstGap t i then E.announce (attach w t) (point w t i) else .absent p

def untilAt (i : Nat) :=
  if FirstGap t i then localAt w t (E.closeAt (attach w t) (point w t i)) else i

def notice (old : Message.Old p) : Nat → Hot.Opening p
  | 0 => (Message.old old).notice 0
  | i+1 => (E.signal w t i).notice (E.untilAt w t i+1)

end

theorem beat_ok (ok : permitted L (attach w t)) (i : Nat) :
    E.beat w t i=block (F.changed (attach w t)) (point w t i) := ite_eq_left ok

theorem steady (w : Journal α M (Record D₀ M V b Aux) g.d)
    (t : Incidence.Program α M V D₀ b Aux g.d) (h : i≤j) :
    E.beat w t i≤E.beat w t j := by
  unfold beat
  split
  · exact (F.changed _).label_mono (point_order _ _ h)
  exact Nat.le_refl _

theorem isGap (h : (E.signal w t i).isSlot) : FirstGap t i := by
  by_cases e : FirstGap t i
  · exact e
  rw [signal,ite_eq_right e] at h
  exact False.elim h

theorem settles (k : FirstGap t i) :
    FirstGap t (E.untilAt w t i) ∧
    point w t (E.untilAt w t i)=E.closeAt (attach w t) (point w t i) := by
  obtain ⟨l,b⟩ := bounds w t i
  obtain ⟨m,n⟩ := E.range b
  rw [untilAt,ite_eq_left k]
  exact receives (Nat.le_trans l m) n

theorem reached (w : Journal α M (Record D₀ M V b Aux) g.d)
    (t : Incidence.Program α M V D₀ b Aux g.d) (i : Nat) :
    i≤E.untilAt w t i := by
  unfold untilAt
  split
  · next h =>
    have e := local_order w t (E.range (bounds w t i).2).1
    rwa [local_point w h] at e
  exact Nat.le_refl _

theorem straight (h : ¬(E.signal w t i).isSlot) :
    E.untilAt w t i=i := by
  unfold untilAt
  split
  · next k =>
    rw [signal,ite_eq_left k] at h
    rw [E.plain h,local_point _ k]
  rfl

theorem announced (h : (E.signal w t i).isSlot) :
    (E.signal w t i).present := by
  have k := E.isGap h
  rw [signal,ite_eq_left k] at h ⊢
  exact E.nonempty h

theorem spaced (l : i<j) (a : (E.signal w t i).isSlot)
    (b : (E.signal w t j).isSlot) : E.untilAt w t i<j := by
  have k := E.isGap a
  have h := E.isGap b
  rw [signal,ite_eq_left k] at a
  rw [signal,ite_eq_left h] at b
  rw [untilAt,ite_eq_left k]
  exact local_lt h (E.apart (point_strict w h l) a b)
    (Nat.le_trans (bounds w t i).1 (E.range (bounds w t i).2).1)

variable {K Y : Type}

def book (w : Journal α M (Record D₀ M V b Aux) g.d)
    (t : Incidence.Program α M V D₀ b Aux g.d)
    (old : Message.Old p) (req : Nat → Hot.Request K Y V) (v : V) : Hot.Booklet p K Y V where
  size := t.length
  clock j := E.beat w t (j-1)
  ordered := fun l => E.steady w t (Nat.sub_le_sub_right l 1)
  notice := E.notice w t old
  request := req
  defaultCharge := v
  forward i := by
    cases i with
    | zero => exact Nat.zero_le _
    | succ j => exact Nat.add_le_add_right (E.reached w t j) 1
  plain i h := by
    cases i with
    | zero => rfl
    | succ j => exact congrArg Nat.succ (E.straight (w:=w) (t:=t) (i:=j) h)
  nonempty i h := by
    cases i with
    | zero => exact (Message.old_plain old h).elim
    | succ j => exact E.announced (i:=j) (w:=w) (t:=t) h
  installed := Message.old_plain old
  apart := by
    intro i j l a b
    cases i with
    | zero => exact (Message.old_plain old a).elim
    | succ i =>
      cases j with
      | zero => omega
      | succ j => exact Nat.succ_lt_succ (E.spaced (w:=w) (t:=t) (Nat.lt_of_succ_lt_succ l) a b)

end Ledger
end
end GSH.Mixed.Cold
