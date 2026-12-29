module

public import GSH.Mixed.BookletShared

@[expose] public section

/-!
The cache alphabet at the start of an episode. Its finite
code stores the actual early packet at each readable age.
Only packets with immutable target data may be added. The
retained cache does not enlarge after an installation.
-/
set_option autoImplicit false
namespace GSH.Mixed.Hot
open GSH.Pay GSH.Control GSH.Beacon PacketSpec
open scoped Classical
noncomputable section
variable {p : Param} {K U V : Type} {L : Limits}

abbrev Register (L : Limits) (K : Type) := Fin L.d → Option K
abbrev Entry (L : Limits) (K U : Type) := U × Register L K

namespace Register
variable (f : K → Goal)
variable {B : Tape K} {O : Offer K U}

theorem listed (L : Limits) (h : Listed K) : Listed (Register L K) :=
  Cold.arrows (Listed.fin _) h.opt

def emit (w : K) : Packet K := ⟨f w,w⟩

def capture (L : Limits) (B : Tape K) : Register L K :=
  fun i => (B i.val).map Packet.raw

def reveal (r : Register L K) : Tape K :=
  fun i => if h : i<L.d then (r ⟨i,h⟩).map (emit f) else none

def Faithful (L : Limits) (B : Tape K) :=
  ∀ ⦃a v⦄, B a=some v → v.target=f v.raw ∧ a<L.d

theorem writes (r : Register L K) : Faithful f L (reveal f r) := by
  intro a v k
  unfold reveal at k
  split at k
  · rename_i g
    obtain ⟨u,_,rfl⟩ := Option.map_eq_some_iff.mp k
    exact ⟨rfl,g⟩
  · contradiction

theorem clear (L : Limits) : Faithful f L (fun _ => none) := by
  intro _ _ k;contradiction

theorem «recall» (h : Faithful f L B) : reveal f (capture L B)=B := by
  funext a
  unfold reveal capture
  cases e : B a with
  | none => split <;> simp [e]
  | some packet =>
    obtain ⟨eq,lo⟩ := h e
    rw [dite_eq_left lo]
    cases packet
    simp_all only [Option.map_some,emit]

def Immutable (O : Offer K U) :=
  ∀ ⦃a v⦄, a<O.span → O.newer a=some v → v.target=f v.raw

theorem width (L : Limits) (m : Mode) : m.width L≤L.d := by
  have := L.window
  cases m <;> simp only [Mode.width] <;> omega

theorem reads (actual : Faithful f L B) (h : Immutable f O) :
    Faithful f L (O.incoming L B) := by
  intro a v k
  unfold Offer.incoming Tape.cut at k
  split at k
  · rename_i small
    refine ⟨?_,Nat.lt_of_lt_of_le small (width _ _)⟩
    unfold Tape.advance at k
    split at k
    · exact h (by assumption) k
    · exact (actual k).1
  · contradiction

theorem keep (n : Nat) (h : Faithful f L B) :
    Faithful f L (Tape.cut n B) := by
  intro a v e
  unfold Tape.cut at e
  split at e
  · exact h e
  · contradiction

theorem hands {u : U} {C : Tape K} (actual : Faithful f L B)
    (h : Immutable f O) (ok : O.run L B=some (.next u C)) : Faithful f L C := by
  have a := reads f actual h
  unfold Offer.run Receipt.act at ok
  split at ok
  · split at ok
    · cases ok
    · dsimp only at ok
      cases e : O.command.install L (O.incoming L B) with
      | none => rw [e] at ok;cases ok;exact keep f _ a

      | some child =>
        rw [e] at ok
        cases child with
        | v _ _ _ => cases ok;exact keep f _ a
        | h _ => cases ok;exact a
  · contradiction

end Register

theorem entry_listed (L : Limits) (k : Listed K) (u : Listed U) :
    Listed (Entry L K U) := u.prod (Register.listed L k)

def restart (L : Limits) : GSH.Pay.Answer K U → Entry L K U
  | .stop u => (u,fun _ => none)
  | .next u a => (u,Register.capture L a)

end
end GSH.Mixed.Hot

