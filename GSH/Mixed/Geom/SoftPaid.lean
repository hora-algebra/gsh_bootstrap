module

public import GSH.Mixed.Geom.SoftSingle

@[expose] public section

/-! The first future seal cannot truncate a canonical flight
at a physical splice, including one after a previous hard U. -/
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


open GSH.Bidding
variable {west east : Nat}
  {a' c' : PortRef A M V D b Aux g.d}
  {Z₁ : Panel W word T t}
  {Z₂ : Panel W word' T t'}

namespace PaidU
variable (paid : PaidU A₀ B o Z (W.coord word west) tag α t' (W.coord word' east))
  (link : Group.ToHigh W word B west)
  (band : Trial.EastBand pin word west)
  (twin : TwinSuffix T W word word' west east o o' t t')
  (small : h₀≤80*g.base)
  (room : EastRoom A₀ t' (W.coord word' east) (S.east tag).2)
include paid link band twin small room

theorem before_seal :
    W.coord word west+Trial.reach g≤Z.stop+headAt (cutSeal Z.rest).1 := by
  have h := paid.display.transfer link band twin small A₀.length_pos room.soft
  have size := room.span
  have length := twin.lengths
  obtain ⟨d⟩ := Z.output.display paid.shared.ha
  have e : SoftZone h₀ (Z.left++Z.frame.emit++Z.rest) (headAt (Z.left++Z.frame.emit))
      (W.coord word west+Trial.reach g) := by
    rw [Z.prefix_size]
    exact Z.text ▸ h
  have eq : headAt (Z.left++Z.frame.emit++Z.rest)=headAt t :=
    congrArg headAt Z.text.symm
  have f := e.cut d.suffix_ok A₀.length_pos (by omega)
  rw [Z.prefix_size] at f
  exact f

theorem first_live :
    A₀.uFirst S t Z.stop≤Z.stop+headAt (cutSeal Z.rest).1 := by
  have live := paid.before_seal link band twin small room
  have first := paid.same
  rw [Z.ref_positions.2] at first
  have := room.close
  omega

end PaidU
end PanelRead
end
end GSH.Fixture
