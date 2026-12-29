module

public import GSH.Observatory.Equal

@[expose] public section

/-!
One-sided reconstruction algorithm, with no condition on its
default when there is no compatible left arm. Its external
parameter t is the independently supplied auxiliary observation.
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

variable {s : GSH.Sites.Scale} {ρ : Pitch r.plan}
    {δ : Int} {F : Geom.Run A} {P : Area k} {reserve : Nat} {letter : A}
    {witness : Defaults D M V}

namespace Excerpt
open RecordView
variable (f : Defaults D M V) (b : Nat)


def Possible (N : r.System Y c) (w : N.Arm) (m : Int) :=
  ∃ l z, N.Pair l w ∧ m=l.face.sum N.s w.face z

def chosen (N : r.System Y c) (w : N.Arm) :=
  if h : ∃ m, Possible N w m then h.choose else 0

def project (s : GSH.Sites.Scale) (N : r.System Y c)
    (f : Defaults D M V) (b : Nat) (q : Int) (w : N.Arm) (t : Aux) :=
  read s N f b q (chosen N w) t

theorem recovered (fits : Fits k s) (h : N.Pair l w) (right : N.low w.tag)
    (eq : m=l.face.sum N.s w.face z) (q : Int) (t : Aux) :
    read s N f b q m t=project s N f b q w t := by
  have a : Possible N w m := ⟨_,_,h,eq⟩
  have yes : ∃ i, Possible N w i := ⟨m,a⟩
  have ok : Possible N w (chosen N w) := by rw [chosen,dite_eq_left yes];exact yes.choose_spec
  exact replay _ _ ⟨right,a,ok⟩ fits _ _

end Excerpt
end
end GSH.Fixture

