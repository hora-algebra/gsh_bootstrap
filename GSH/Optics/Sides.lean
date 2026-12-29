module

public import GSH.Optics.Labels

@[expose] public section

/-!
The two physical incidence flags and the trim commanded
by the right name. Only the unbounded top threshold is
needed in addition to the detected names.
-/
set_option autoImplicit false
namespace GSH.Fixture
noncomputable section
open Classical Mixed Mixed.PacketSpec Setup Dispatch Necklaces Terminal
variable {A M V J H E X Y : Type} {T : Avoider.Action A M V} {p : Param}
    {U : Beacon.Tables p} {n : Nat} {D : Beacon.Ports U n}
    {K : Service T p} {c : Nat}
    {G : Pinning.Config E K.n K.τ} {S : Station K G}
    {L : Orbit.Lamp A} {a : Orbit.Factors L} {clock : Clock D a}
    {C : Equipment S D L.Q} {π : CountClock.Plan J H S.tag}
    {d z reach Ys width margin x y m : Int}

variable {e : Line C a} {k : First e} {r : Level k}
    {i : Int} {b j : Nat}

open CountClock
variable {q u v : Int} {N : r.System Y c}
    {l l' w : N.Arm} {src : N.Sender} {tgt : N.Receiver}
    {α : k.Opening} {β : k.Closing} {γ : k.Label}
    {Aux : Type}

namespace Reading

theorem left_flag (N : r.System Y c) (m : Int) :
    (N.table.kind m).left=(direct N m).names.left.isSome :=
  ((N.table.read m).sides _).1

theorem right_flag (N : r.System Y c) (m : Int) :
    (N.table.kind m).right=(direct N m).names.right.isSome :=
  ((N.table.read m).sides _).2.1

theorem index (N : r.System Y c) (m : Int) :
    N.table.trim m=(((direct N m).names.right).map (fun β => β.2.1.val)).getD 0 :=
  N.trim m

theorem index_bound (N : r.System Y c) (m : Int) :
    N.table.trim m≤3*e.early.d.toNat := by
  rw [index]
  cases (direct N m).names.right with
  | none => exact Nat.zero_le _
  | some v => exact Nat.le_of_lt_succ v.2.1.isLt

variable (f : Defaults D M V) (b : Nat) (q : Int) (t : Aux)

theorem at_open (u : (direct N m).names.left=some α) :
    (N.table.kind m).left ∧
    ((direct N m).payload b q f t).left=α := by
  rw [left_flag,payload,u];exact ⟨rfl,rfl⟩

theorem at_close (u : (direct N m).names.right=some β) :
    (N.table.kind m).right ∧ N.table.trim m=β.2.1.val ∧
    ((direct N m).payload b q f t).right=β.1 := by
  rw [right_flag,payload,index,u];exact ⟨rfl,rfl,rfl⟩

theorem two (u : (direct N m).names=⟨some α,some β⟩) :
    ((direct N m).payload b q f t)=⟨α,β.1,none,none,none,t⟩ := by
  rw [payload,suffix,prefixAge,fromLabel,u];rfl

end Reading
end
end GSH.Fixture

