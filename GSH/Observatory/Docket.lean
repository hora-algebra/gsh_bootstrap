module

public import GSH.Observatory.Width

@[expose] public section

/-!
A single physical low receiver determines the interval docket
at every admissible offset. The total votes are checked on
the full family of compatible left arms.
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

namespace RecordView
variable {a₀ b₀ : CountClock.Screen} {test : S.tag → Prop}

structure Linked (N : r.System Y c) (w : N.Arm) (m i : Int) : Prop where
  low : N.low w.tag
  first : ∃ l z, N.Pair l w ∧ m=l.face.sum N.s w.face z
  last : ∃ l z, N.Pair l w ∧ i=l.face.sum N.s w.face z

namespace Linked
variable (h : Linked N w m i)
include h

theorem raw : Reading.direct N m=Reading.direct N i := by
  obtain ⟨_,_,f,p⟩ := h.first
  obtain ⟨_,_,g,q⟩ := h.last
  exact Reading.same f p g q

theorem action (ρ : Pitch r.plan) (small : -k.Z≤δ ∧ δ≤k.Z) :
    N.action ρ (ρ.q*m+δ) a₀ b₀ test=N.action ρ (ρ.q*i+δ) a₀ b₀ test := by
  obtain ⟨_,_,f,p⟩ := h.first
  obtain ⟨_,_,g,q⟩ := h.last
  apply congrArg Machine.decideJ
  funext j
  apply propext
  exact and_congr ((f.lowSignal h.low p small j).trans (g.lowSignal h.low q small j).symm) Iff.rfl


theorem testEq (ρ : Pitch r.plan) (small : -k.Z≤δ ∧ δ≤k.Z) (j : S.tag) :
    N.trigger ((ρ.q*m+δ-e.early.reach)/ρ.q) j ↔
      N.trigger ((ρ.q*i+δ-e.early.reach)/ρ.q) j := by
  obtain ⟨_,_,f,p⟩ := h.first
  obtain ⟨_,_,g,q⟩ := h.last
  have a (t : Int) : (ρ.q*t+δ-e.early.reach)/ρ.q=t+(δ-e.early.reach)/ρ.q := by
    rw [show ρ.q*t+δ-e.early.reach=δ-e.early.reach+ρ.q*t by omega,
      Int.add_mul_ediv_left _ _ (Int.ne_of_gt ρ.pos),Int.add_comm]
  rw [a,a]
  have d := Fits.divide r ρ small
  exact f.trigger_eq p h.low g q d.1 d.2

theorem record (ρ : Pitch r.plan) (small : -k.Z≤δ ∧ δ≤k.Z) :
    (r.circuit N).record ρ (ρ.q*m+δ)=(r.circuit N).record ρ (ρ.q*i+δ) := by
  apply Prod.ext
  · funext z;exact h.action _ small
  funext j
  unfold Circuit.record
  dsimp only
  exact decide_eq_decide.mpr (h.testEq ρ small j)

theorem tables (ρ : Pitch r.plan) (fits : Fits k s) :
    Intervals.put s (r.circuit N) ρ m=Intervals.put s (r.circuit N) ρ i := by
  funext j
  exact h.record ρ (fits.slot j)

end Linked
end RecordView
end
end GSH.Fixture

