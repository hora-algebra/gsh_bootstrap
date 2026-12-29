module

public import GSH.Optics.Payload

@[expose] public section

/-!
A true occurrence with just one low offer can never have the
same physical label on both sides. These projections also
allow the opposite arm to have no physical tag at all.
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
open Machine

theorem selected (cnt : N.Contact m z src tgt)
    (h : distinct src tgt) : (direct N m).names=⟨src.inc,tgt.inc⟩ := cnt.reads h

theorem from_left (cnt : N.Contact m z (.long l) tgt)
    (h : N.name l.tag=.inl (α,β)) (no : tgt.inc=none) :
    (direct N m).names=⟨some α,none⟩ := by
  rcases cnt.divide with d|⟨l',w,f,rfl,p⟩
  · rw [selected cnt d,no,Sender.inc,h];rfl
  · cases f
    rw [Receiver.inc,←p.same,h] at no
    cases no

theorem from_right (cnt : N.Contact m z src (.long w))
    (h : N.name w.tag=.inl (α,β)) (no : src.inc=none) :
    (direct N m).names=⟨none,some β⟩ := by
  rcases cnt.divide with d|⟨l,w',rfl,f,p⟩
  · rw [selected cnt d,no,Receiver.inc,h];rfl
  · cases f
    rw [Sender.inc,p.same,h] at no
    cases no

theorem from_both {α' : k.Opening} {β' : k.Closing}
    (cnt : N.Contact m z (.long l) (.long w))
    (h : N.name l.tag=.inl (α,β)) (h' : N.name w.tag=.inl (α',β'))
    (d : l.tag≠w.tag) :
    (direct N m).names=⟨some α,some β'⟩ := by
  have f : distinct (.long l) (.long w) :=
    fun _ x y => d (Option.some.inj (x.trans y.symm))
  rw [selected cnt f,Sender.inc,h,Receiver.inc,h'];rfl

end Reading
end
end GSH.Fixture

