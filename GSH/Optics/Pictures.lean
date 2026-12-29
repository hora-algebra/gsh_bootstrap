module

public import GSH.Optics.Detector

@[expose] public section

/-!
The two single-arm projections to the incidence alphabet
only use the direct numerical readings.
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

theorem nonnegative (h : tgt.valid) : 0≤tgt.age := by
  cases tgt with
  | short y => rw [Machine.Receiver.literal];exact h.1
  | extra y => rw [Machine.Receiver.other];exact h.1
  | long t =>
    change 0≤t.face.age N.s
    rcases N.cases' t.tag with ⟨d,f,g⟩|⟨g,u⟩
    · have a := (Machine.Right.direct h d f g).span.1
      have := N.s.basePos;omega
    · have a := (Machine.Right.high h g u).span.1
      have := N.s.cp;omega

theorem left_picture (cnt : N.Contact m z (.long l) tgt)
    (h : N.name l.tag=.inl (α,β)) (no : tgt.inc=none) :
    k.lens.picture tgt.age (direct N m).brief (direct N m).residue := by
  obtain ⟨p,q⟩ := cnt.left_single h no
  refine ⟨nonnegative cnt.receive,(bottom ..).trans p.symm,?_⟩
  by_cases t : tgt.age≤k.Y
  · have k₀ : (direct N m).brief=some tgt.age := by
      apply pick_eq
      intro y
      exact (q y).trans ⟨fun r => r.1.symm,fun e => ⟨e.symm,e.symm ▸ t⟩⟩
    rw [k₀]
    exact ⟨rfl,Int.le_trans t k.order⟩
  · have k₀ : (direct N m).brief=none := by
      apply pick_none
      intro y e₀
      obtain ⟨w,p⟩ := (q y).mp e₀
      exact t (w.symm ▸ p)
    rw [k₀]
    exact Int.lt_of_not_ge t


theorem shallow_picture (cnt : N.Contact m z (.short x) (.long w))
    (h : N.name w.tag=.inl (α,β)) (pos : 0≤x) :
    k.lens.picture x (direct N m).signed ((direct N m).residue-k.vcode β) := by
  have b := (cnt.right_single h).2
  rw [Machine.Sender.literal] at b
  refine ⟨pos,(adjust ..).trans b.symm,?_⟩
  rw [(front cnt h).1]
  exact ⟨rfl,cnt.send.2⟩

theorem deep_picture (cnt : N.Contact m z (.long l) (.long w))
    (u : N.name l.tag=.inr γ) (v₀ : N.name w.tag=.inl (α,β)) :
    k.lens.picture (l.face.age N.s) (direct N m).signed
      ((direct N m).residue-k.vcode β) := by
  have a := (Machine.Left.high cnt.send _ u).span.1
  have b : k.Y<N.s.W := r.tune.large.2.1
  have := N.s.wc
  have := N.s.cp
  refine ⟨by omega,(adjust ..).trans (cnt.right_single v₀).2.symm,?_⟩
  rw [(deep cnt u v₀).1]
  change k.Y<l.face.age N.s
  omega

end Reading
end
end GSH.Fixture

