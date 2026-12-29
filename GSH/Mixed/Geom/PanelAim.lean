module

public import GSH.Mixed.Geom.PanelV
public import GSH.Boundary.Right
public import GSH.Vantage.Receiver
public import GSH.Startup.Sweep

@[expose] public section

/-! Right-hand designation on the common suffix. The grid reading is
taken exactly at the seam, although the receiver may have used an angular
sample on either side. -/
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


open Geom Geom.Tape Cold Machine
variable {g : RawScale} {R : Raw A g} {W : Geom.Control R} {pin : Pins W}
    {word word' : Word A} {j₀ i₀ a₀ c₀ n₀ h₀ b₀ : Nat} {C₀ : Code A M}
    {o : Run A → Prior → Incidence.Record D M V b Aux}
    {t : Incidence.Program A M V D b Aux g.d}
    {A₀ : Almanac T R s C₀ h₀ (Incidence.Record D M V b Aux)}
    {Z : Panel W word T t} {Q B : Group A}

namespace PanelRead
variable {base window : Nat} {tag : S.tag}

variable {brief : Option Int} {issued : Option (Incidence.Origin b V)}
    {o' : Run A → Prior → Incidence.Record D M V b Aux}
    {t' : Incidence.Program A M V D b Aux g.d}

open GSH.Pay
variable {H₀ H₁ : Trial.Cut A} {rawPad rawTail : Word A}
    {B' Q' : Group A}
    {ok' : WellFormed h₀ t'} {cmd : Instructions D M V} {req : Dispatch.Lists p}
    {target cost : Nat} {turn : Bool} {slot : Fin n} {d₀ : Int}
    {opt : Fin n → Int → Prop}


theorem named_at (fit : Startup.Range A₀ (r.circuit N))
    (seen : Circuit.Receiver S (A₀.grid t) c₀ tag y) :
    East.read S (A₀.seam t c₀)=some (S.east tag) := by
  obtain ⟨arm,h,v,near,lo,hi,eq,_⟩ := seen
  unfold Circuit.nearby at near
  have := fit.headroom
  have := fit.reach
  have := fit.grid
  exact A₀.named S arm lo hi fit.grid (x:=h) ⟨by omega,by omega⟩ (by rw [fit.grid];exact eq)

theorem named_again
    (fit : Startup.Range A₀ (r.circuit N))
    (delay : 0≤A₀.P.program.delay)
    (pair : Boundary.Suffix A₀ t t' c₀ b₀)
    (seen : Circuit.Receiver S (A₀.grid t') b₀ tag y) :
    East.read S (A₀.seam t c₀)=some (S.east tag) := by
  have same := pair.grid (x:=c₀) (by omega)
  rw [show (c₀:Int)+((b₀:Int)-c₀)=b₀ by omega] at same
  have eq : A₀.seam t c₀=A₀.seam t' b₀ := by
    unfold Almanac.seam Mix.Tiles.top
    rw [same]
    simp only [Mix.Tiles.Tile.move]
    omega
  rw [eq,named_at fit seen]

theorem aim_same (pair : Boundary.Suffix A₀ t t' c₀ b₀) (turn : Bool) :
    A₀.aim t c₀ turn+b₀=A₀.aim t' b₀ turn+c₀ :=
  Shield.offer_same (Dispatch.bit s turn) pair.shield

theorem aim_live (pair : Boundary.Suffix A₀ t t' c₀ b₀)
    (live : A₀.aim t' b₀ turn<(A₀.line t').bound) :
    A₀.aim t c₀ turn<(A₀.line t).bound := by
  have := aim_same pair turn
  have pos : (A₀.line t).bound+b₀=(A₀.line t').bound+c₀ := pair.shield.stop
  omega

end PanelRead
end
end GSH.Fixture
