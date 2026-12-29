module

public import GSH.Mixed.Geom.PanelBearer

@[expose] public section

/-! Actual high service arms satisfy the mixed V certificate on the
ordinary family, the backup family and the displaced family. -/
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

open Startup High
variable {window base : Nat} {ok : WellFormed h₀ t}
    {cmd : Station.Calls p M V X K.n} {family : High.Family K.n}
    {call₀ : Dispatch.Call p M V} {slot : Fin n} {bit : Bool}
    {screen : Mix.Tiles.Grid} {role : Physical.Role K.n}
    {display : Int → Prop} {f : High.Line A}
    {kit : Wiring.Harness C r.plan} {assign : S.tag → Int → Int → Y}

namespace PanelRead
variable (seat : Startup.Seated W A₀ (r.circuit N))
    (lane : InLane (A₀.actual t ok) W word o window base i₀)
    (flight : Flight seat.pins word s base a₀)
include lane flight
variable {tag : S.tag} {key : G.J} {veto : Int → Prop}

theorem short_badge (arm : S.B.west tag ((W.coord word a₀:Int)-i₀)) :
    PhysicalWest N seat.pins word s base a₀ tag := by
  have span := nearSpan.of_left arm.1
  rw [Int.toNat_natCast] at span
  have := seat.fits.width
  have := lane.size_bound
  have := lane.position flight
  have := flight.margin
  unfold nearSpan at span
  obtain ⟨i,key,l,r⟩ := lane.sweep (x:=100*s.R) (Nat.le_refl _)
  exact .direct ⟨i,key.align,key.key,by omega,by omega⟩ arm (by omega)

theorem ordinary_badge
    (hit : S.Real cmd call₀ (High.shift (High.line R.letter (Tape.letters t)) i₀)
      z family veto display tag ((W.coord word a₀:Int)-i₀) y) :
    PhysicalWest N seat.pins word s base a₀ tag := by
  have west := hit.2.2.2.2.2.1.1
  have east := (hit.2.2.2.2.2.2.2.2 _ (fun _ _ _ => rfl)).1.1
  exact short_badge seat lane flight ⟨west,_,east⟩

theorem backed_badge (hit : S.Far key veto display (High.line R.letter (Tape.letters t))
    i₀ z q role tag ((W.coord word a₀:Int)-i₀) ((W.coord word a₀:Int)-i₀) y) :
    PhysicalWest N seat.pins word s base a₀ tag :=
  short_badge seat lane flight ⟨hit.west.1,_,(hit.east _ (fun _ _ _ => rfl)).1.1⟩

theorem moved_badge {κ ζ : Int}
    (land : Landing A₀ (r.circuit N) W word t base i₀ y ρ f b₀ F)
    (far : S.Far key veto display (High.line R.letter (Tape.letters t)) i₀ z
      (S.F.lev K.n).L .positive tag u ((W.coord word a₀:Int)-i₀) v)
    (allowed : L.Q<ρ.q → L.allowed ρ.q f (W.coord word a₀) κ)
    (move : (r.circuit N).Movement r.wiring ρ f i₀ z (basePoint R F base i₀)
      b₀ (F.count R) call₀ assign tag u ((W.coord word a₀:Int)-i₀) ζ δ γ l w)
    (name : S.name key=call₀)
    (sight : Circuit.Sight (High.line R.letter (Tape.letters t)) (plainAt T R t)
      (W.coord word a₀) (10*(r.circuit N).Ys) ρ f b₀) (slot : Fin n) :
    PhysicalWest N seat.pins word s base a₀ tag := by
  obtain ⟨phase,span,_⟩ := land.shifted seat lane flight
    (slot:=slot) (C₁:=r.wiring) (z₀:=z) (name:=call₀) (assign:=assign) (display:=display)
    ⟨_,_,_,_,_,_,_,_,_,_,_,name,far,allowed,move,sight⟩
  have pos : (W.coord word a₀:Int)+base=i₀+(a₀:Int) := by
    have := lane.position flight
    omega
  have starts := move.starts
  rw [show i₀+((W.coord word a₀:Int)-i₀)=W.coord word a₀ by omega,
    (land.ages pos).1] at starts
  have lead : γ.lead=i₀-basePoint R F base i₀ := move.source.lead
  unfold basePoint at lead
  have cut := move.source.actual.cut
  have := (land.bounds lane).2.1
  have := lane.size_bound
  exact .moved phase span (by omega) move.source.actual.valid move.source.actual.high
    starts.symm move.source.tag (by omega)
    ⟨far.west.1,_,(far.east _ (fun _ _ _ => rfl)).1.1⟩
    move.source.forward (by omega) move.source.lift

end PanelRead
end
end GSH.Fixture
