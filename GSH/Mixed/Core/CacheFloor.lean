module

public import GSH.Mixed.Core.Checkpoint

@[expose] public section

/-!
The semantic cache and actual floor on a changing chronology.
The new floor is the intersection with the physical remaining
width. We may also count permanently expired entries in that
intersection, which has no effect on any lookup.
-/
set_option autoImplicit false
namespace GSH.Pay
open GSH.Recall
variable {α S : Type} {A : Line} {P : Path A} {s t a d : Nat}
  {K T : Tape α} {L : Limits} {e : Offer α S} {entry : Nat → Option (Packet α)}

def Full (P : Path A) (entry : Nat → Option (Packet α)) (d s : Nat) (T : Tape α) : Prop :=
  ∀ a, a<d → T a =
    if a≤s ∧ P.floor s ≤ s-a then entry (P.time (s-a)) else none

def widthAfter (e : Offer α S) (L : Limits) (T : Tape α) : Nat :=
  let k := e.command.mode.width L
  match e.command.install L (e.incoming L T) with
  | some (.h _) => k
  | some (.v _ a _) => min k (a+1)
  | none => min k 1

def Mode.change : Mode → Bool
  | .generalH | .generalV => true
  | _ => false

theorem cap_cap (a b : Nat) (K : Tape α) :
    Tape.cut a (Tape.cut b K)=Tape.cut (min b a) K := by
  funext i
  simp only [Tape.cut]
  split <;> split <;> first | rfl | omega | split <;> first | rfl | omega

theorem next_data {y : S} (paid : e.run L K=some (.next y T)) :
    T=Tape.cut (widthAfter e L K) (Tape.advance e.span e.newer K) := by
  unfold Offer.run Receipt.act at paid
  split at paid
  · split at paid
    · cases paid
    · simp at paid
      rw [←paid.2]
      unfold widthAfter
      cases h : e.command.install L (e.incoming L K) with
      | none => exact cap_cap _ _ _
      | some child =>
        cases child with
        | h _ => rfl
        | v _ _ _ => exact cap_cap _ _ _
  · contradiction

/-- The local facts on a consecutive step between *payments*.
Any number of visits can occur in its interior. The original
immutable entries are read exactly where due. -/
structure Segment (P : Path A) (entry : Nat → Option (Packet α)) (L : Limits)
    (s t : Nat) (e : Offer α S) (K : Tape α) : Prop where
  growth : s<t
  actual : t≤P.last
  age : e.span=t-s
  unchanged : P.floor (t-1)=P.floor s
  here : ∀ a, a<e.span → e.newer a=entry (P.time (t-a))
  changed : P.general t=e.command.mode.change
  restriction : P.floor t=max (P.floor s) (t+1-widthAfter e L K)

namespace Segment
variable (h : Segment P entry L s t e K) (cache : Full P entry L.d s K)
include h cache

theorem advance (young : a<L.d) :
    Tape.advance e.span e.newer K a=
    if a≤t ∧ P.floor s ≤ t-a then entry (P.time (t-a)) else none := by
  have := h.growth
  have := h.age
  have := P.feasible s (Nat.le_trans (Nat.le_of_lt h.growth) h.actual)
  unfold Tape.advance
  split
  · rename_i new
    rw [h.here _ new,ite_eq_left (by omega)]
  · rw [cache _ (by omega),show s-(a-e.span)=t-a by omega]
    split <;> split <;> first | rfl | omega

theorem preserve {x : S} (paid : e.run L K=some (.next x T)) :
    Full P entry L.d t T := by
  intro i young
  rw [next_data paid,h.restriction]
  unfold Tape.cut
  rw [h.advance cache young]
  split <;> split <;> first | rfl | omega | split <;> first | rfl | omega

theorem read {v : Packet α}
    (original : ∀ j w, entry j=some w → A.post j)
    (normal : e.command.mode.change=false)
    (old : L.R ≤ a) (young : a<L.d)
    (seen : Tape.advance e.span e.newer K a=some v) :
    a ≤ t ∧ P.Witness L.R L.d (t-a) t ∧ entry (P.time (t-a))=some v := by
  rw [h.advance cache young] at seen
  split at seen
  · rename_i present
    have := L.age
    exact ⟨by omega,⟨⟨by omega,h.actual,h.changed.trans normal,
      by rw [h.unchanged]; exact present.2⟩,original _ _ seen,by omega,by omega⟩,seen⟩
  · contradiction

theorem mandatory {x : Answer α S}
    (original : ∀ j w, entry j=some w → A.post j)
    (high : e.command.mode=.orbitH a) (paid : e.run L K=some x) :
    P.Witness L.R L.d (t-a) t := by
  obtain ⟨v,age,young,seen⟩ := e.mandatory high paid
  exact (h.read cache original (by rw [high]; rfl) age young seen).2.1

end Segment

theorem prepare_v {o : Order α} {v : Packet α} {r : Goal}
    (given : o.prepare L T=some (.v v a r)) :
    o=.recallV a ∧ Tape.lookup L T a=some v ∧ v.target.adjust L a=some r := by
  cases o with
  | skip => contradiction
  | issueH p =>
    simp only [Order.prepare] at given
    split at given <;> simp at given
  | recallV b =>
    obtain ⟨rfl,read,adjust⟩ := Order.acquired given
    exact ⟨rfl,read,adjust⟩

theorem install_v {v : Packet α} {r : Goal}
    (given : e.command.install L (e.incoming L K)=some (.v v a r)) :
    e.command.mode.change=false ∧ L.R ≤ a ∧ a < L.d ∧
    Tape.advance e.span e.newer K a=some v ∧ v.target.adjust L a=some r := by
  unfold Receipt.install at given
  split at given
  · rename_i permit
    cases prep : e.command.order.prepare L (e.incoming L K) with
    | none => simp [prep] at given
    | some owner =>
      rw [prep] at given
      simp at given
      rw [given.2] at prep
      obtain ⟨order,read,target⟩ := prepare_v prep
      obtain ⟨old,young,seen⟩ := Tape.lookup_pos read
      have room := Tape.lookup_below (A:=Tape.advance e.span e.newer K) read
      unfold Offer.incoming Tape.cut at seen
      rw [ite_eq_left room] at seen
      refine ⟨?_,old,young,seen,target⟩
      rw [order] at permit
      cases eq : e.command.mode <;> simp [eq,Mode.permit,Mode.change] at *
  · contradiction

theorem Segment.recalls {v : Packet α} {r : Goal}
    (h : Segment P entry L s t e K) (cache : Full P entry L.d s K)
    (original : ∀ j w, entry j=some w → A.post j)
    (given : e.command.install L (e.incoming L K)=some (.v v a r)) :
    a ≤ t ∧ P.Witness L.R L.d (t-a) t ∧
    entry (P.time (t-a))=some v ∧ v.target.adjust L a=some r := by
  obtain ⟨normal,old,young,seen,target⟩ := install_v given
  obtain ⟨live,post,raw⟩ := h.read cache original normal old young seen
  exact ⟨live,post,raw,target⟩

end GSH.Pay
