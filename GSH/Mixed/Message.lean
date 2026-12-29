module

public import GSH.Mixed.Voices

@[expose] public section

/-!
The regular content of every opening in an actual segment.
Unoccupied gaps including extra zero positions carry a fixed
null signal and never introduce an additional application.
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


structure Message (p : Param) where
  present : Prop
  isSlot : Prop
  row : Beacon.Past p
  life : Nat
  column : Beacon.Future p
  weak : Prop

namespace Message

def absent (p : Param) : Message p :=
  ⟨False,False,.atEnd .singleU 0,0,.place .singleV 0,False⟩

def notice (M : Message p) (k : Nat) : Hot.Opening p :=
  ⟨M.present,M.isSlot,k,M.row,M.life,M.column,M.weak⟩

abbrev Old (p : Param) := Option (Beacon.Past p × Nat)

def old (a : Old p) : Message p :=
  match a with
  | none => absent p
  | some (row,life) => ⟨True,False,row,life,.place .singleV 0,False⟩

theorem old_plain (a : Old p) : ¬(old a).isSlot := by
  cases a <;> exact id

def high (row : Beacon.Past p) (column : Beacon.Future p) : Message p :=
  ⟨True,False,row,capacity p,column,False⟩

def low (w : Prop) (a c : PortRef α M V D₀ b Aux d) : Message p :=
  ⟨True,True,c.row,capacity p,a.column,w⟩

def well (M : Message p) := M.isSlot → M.present

end Message

structure Ledger (F : Almanac T R s C L (Record D₀ M V b Aux)) where
  voice : Voices F p
  pilot : Pilots F
  radius : Nat
  times : Hot.FrameTimes
  first : 23+2*radius≤times.delay
  wait : pilot.lag≤times.delay

open Almanac
namespace Ledger
variable (E : Ledger F)

def announce (w : Journal α M (Record D₀ M V b Aux) g.d) (i : Nat) : Message p :=
  if permitted L w then
    match PortRef.folded L (Journal.erase w) i with
    | some (a,c) => .low (E.pilot.Qualified E.radius w i) a c
    | none => if Attend (F.changed w) i then
       .high (E.voice.row (Journal.erase w) i) (E.voice.column (Journal.erase w) i)
       else .absent p
  else .absent p

def closeAt (_ : Ledger F) (w : Journal α M (Record D₀ M V b Aux) g.d) (i : Nat) :=
  if permitted L w then
    ((PortRef.slot L (Journal.erase w) i).map (fun y => y.2.output)).getD i
  else i

theorem marked : Marked E.announce := by
  have good : Observable (fun w : Journal α M (Record D₀ M V b Aux) g.d => permitted L w) :=
    (syntax_regular F.ha F.hm F.hd L).via Journal.forgotten
  have first := F.opening.two (E.pilot.marked E.radius) (fun a b => (a,b))
  have next := E.voice.readRow.erase.two E.voice.readColumn.erase Prod.mk
  apply (((Marked.word good).two first Prod.mk).two
    (F.recorded.attended.two next Prod.mk) Prod.mk).by_equal
  intro w i v j _ _ h
  simp only [Prod.mk.injEq] at h
  obtain ⟨⟨ok,look,q⟩,live,left,right⟩ := h
  by_cases w0 : permitted L w
  · have v0 : permitted L v := ok ▸ w0
    simp only [w0,v0,true_and] at live
    simp only [announce,w0,v0,ite_true,look,q,live,left,right]
  · have v0 : ¬permitted L v := ok ▸ w0
    simp only [announce,w0,v0,ite_false]

theorem low_at (ok : permitted L w) (h : a.Own c L (Journal.erase w)) :
    E.announce w a.output = Message.low (E.pilot.Qualified E.radius w a.output) a.norm c.norm ∧
      E.closeAt w a.output=c.output := by
  simp only [announce,closeAt,ok,ite_true,h.folded F.opening_size,h.slot F.opening_size]
  exact ⟨trivial,rfl⟩

theorem folded_none (ok : permitted L w) (live : Attend (F.changed w) i) :
    PortRef.folded L (Journal.erase w) i=none := by
  cases eq : PortRef.folded L (Journal.erase w) i with
  | none => rfl
  | some v =>
    obtain ⟨a,c⟩ := v
    obtain ⟨x,y,r,rfl,_⟩ := PortRef.fold_ok eq
    have d := r.start.1.distinct ok live
    unfold PortRef.atSlot at d
    omega

theorem high_at (ok : permitted L w) (live : Attend (F.changed w) i) :
    E.announce w i=Message.high (E.voice.row (Journal.erase w) i)
      (E.voice.column (Journal.erase w) i) := by
  simp only [announce,ok,ite_true,folded_none ok live,live]

theorem slot : (E.announce w i).isSlot ↔
    permitted L w ∧ ∃j, PortRef.Owned L (Journal.erase w) i j := by
  constructor
  · intro h
    unfold announce at h
    split at h
    · next yes =>
      cases e : PortRef.folded L (Journal.erase w) i with
      | none =>
        rw [e] at h
        by_cases b : Attend (F.changed w) i
        · simp only [b,ite_true] at h
          exact False.elim h
        · simp only [b,ite_false] at h
          exact False.elim h
      | some pair =>
        obtain ⟨x,y⟩ := pair
        obtain ⟨x',y',k,rfl,_⟩ := PortRef.fold_ok e
        exact ⟨yes,_,k.owned⟩
    exact False.elim h
  · rintro ⟨ok,_,u⟩
    obtain ⟨a,c,r,rfl,_⟩ := PortRef.Owned.spots u
    rw [(E.low_at ok r).1]
    trivial

