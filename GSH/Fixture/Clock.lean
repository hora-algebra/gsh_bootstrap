module

public import GSH.Fixture.Names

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

namespace Level
variable (r : Level k)

theorem phase : 0<S.F.N :=
  S.F.toFrame.positive

def circuit (N : r.System Y c) : Circuit L C N where
  num := e.early.num
  reach := e.early.reach
  step := e.early.step
  Ys := e.early.Ys
  reg := e.early.reg
  base := e.period
  spread := e.gap
  long := by
    have := e.large;have := e.broad;have := e.tower;have := phase (S:=S)
    omega
  tower := by have := e.tower;have := e.positive;have := e.broad;omega
  wide := e.broad
  high := e.large

theorem localClock (N : r.System Y c) (many : 9<c) : (r.circuit N).Local := by
  have far : S.F.N≤e.early.reach ∧ e.early.reach≤e.early.d := by
    have := e.spine;have := e.large;have := phase (S:=S);omega
  exact ⟨e.setup,k.reserve,many,e.budget,k.margins,far⟩

theorem early (N : r.System Y c) : (r.circuit N).early=e.early := rfl

theorem enough (N : r.System Y c) :
    1000*(r.circuit N).Ys<(r.circuit N).step ∧
    (r.circuit N).reach+S.F.N≤r.plan.d :=
  ⟨e.tower,e.spine.2⟩

theorem known (N : r.System Y c) : N.s.W=r.W := rfl
theorem turn (clock : Clock D a) : U.total∣r.W := Int.dvd_trans (k.total clock) r.tune.td

end Level
end
end GSH.Fixture

