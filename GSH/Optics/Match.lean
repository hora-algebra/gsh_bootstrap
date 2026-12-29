module

public import GSH.Optics.Single

@[expose] public section

/-!
On a physical low agreement the right can replay the actual
observation. The right name also certifies the residual count
modulo the signed-event order.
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

theorem left_tick (h : N.Left l) (tag : N.name l.tag=.inl (α,β)) :
    l.face.age N.s%k.lens.T=0 := h.bottom tag

theorem right_tick (h : N.Right w) (tag : N.name w.tag=.inl (α,β)) :
    w.face.age N.s%k.lens.T=k.vcode β := (h.bottom tag).2

theorem tick {α' : k.Opening} {β' : k.Closing}
    (cnt : N.Contact m z (.long l) (.long w))
    (tag : N.name l.tag=.inl (α,β)) (tag' : N.name w.tag=.inl (α',β')) :
    m%k.lens.T=k.vcode β' := by
  rw [cnt.equation]
  exact (k.bottom.counterLeft (g:=w.face) (f:=l.face) r.factor z
    (left_tick cnt.send tag)).symm.trans (right_tick cnt.receive tag')

theorem agreement (cnt : N.Contact m z (.long l) (.long w))
    (tag : N.name w.tag=.inl (α,β)) (same : l.tag=w.tag) (pad : 0≤z) :
    200≤N.s.theta m ∧ m%k.lens.T=k.vcode β ∧
    direct N m=receipt N w ∧ N.table.kind m=N.output w ∧
    N.table.trim m=(((receipt N w).names.right).map k.trim).getD 0 ∧
    m%r.W=(N.data w.tag).n₀ := by
  have h := cnt.pair same
  have t := cnt.equation
  exact ⟨h.long t ⟨_,_,tag⟩ pad,tick cnt (by rw [same,tag]) tag,
    paid h t,h.kind t,h.shift t,h.bot t⟩

end Reading
end
end GSH.Fixture

