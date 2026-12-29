module

public import GSH.Fixture.Clock
public import GSH.Periods.Criterion

@[expose] public section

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

open High Mix.Period

theorem firstGate (S : Station K G) : (Periods.onset S:Int)=Circuit.threshold S := by
  have := S.width_bounds
  unfold Periods.onset Circuit.threshold;omega

theorem lastGate (S : Station K G) : Periods.cutoff S=Circuit.gate S := rfl

theorem applyGate {family : Family K.n} {f g : High.Line A}
    (shape : S.Shape (High.shift f x) z family) :
    Periods.test S (High.shift f x) (High.shift g x) ↔ Circuit.Inner S family f g x := by
  rw [Periods.criterion shape]
  constructor
  · intro ok early j l h
    have e := ok early (j-x) (by omega) (by rw [lastGate];omega)
    rw [High.shift,High.shift,show x+(j-x)=j by omega] at e
    exact e
  intro ok early j l h
  rw [lastGate] at h
  exact ok early _ (by omega) (by omega)

end
end GSH.Fixture

