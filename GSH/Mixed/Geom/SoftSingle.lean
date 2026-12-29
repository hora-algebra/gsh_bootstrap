module

public import GSH.Mixed.Geom.SoftRoom

@[expose] public section

/-! Transport of every active declaration strictly beyond a
physical single-U output into the high donor. -/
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

namespace SingleU
variable (single : SingleU k B o Z h₀ (W.coord word west) α)
  (link : Group.ToHigh W word B west)
  (band : Trial.EastBand pin word west)
  (twin : TwinSuffix T W word word' west east o o' t t')
  (small : h₀≤80*g.base) (pos : 0<h₀)
include single link band

theorem strict (actual : Z₁.Actual o) (active : Z₁.frame.kind≠.passive)
    (after : Z.stop<Z₁.stop) :
    west<Z₁.run.lo ∧ W.coord word west<Z₁.stop := by
  have late : Z.stop≤Z₁.start :=
    Spot.prior (Panel.known (Nat.le_refl _) single.active)
      (Panel.known (Nat.le_refl _) active) after
  have long := Panel.long active
  have := single.near
  have := W.margins
  have := g.positive
  exact ⟨single.sender.strict_later link band single.actual single.run actual active late,
    by omega⟩

include twin small pos

theorem subsequent (a : a'.Known h₀ t) (after : Z.stop<a'.output) :
    ∃ b' : PortRef A M V D b Aux g.d,
      SeenAs h₀ t t' ((W.coord word' east:Int)-W.coord word west) a' b' ∧
      W.coord word' east<b'.output := by
  obtain ⟨z,wit,act,rfl⟩ := Panel.at_ref twin.left.text small pos a
  obtain ⟨early,le⟩ := single.strict link band wit act after
  obtain ⟨v,_,same⟩ := twin.panels wit early
  exact ⟨v.ref,observedAs small pos same act,by
    have := same.stop
    rw [v.ref_positions.2]
    omega⟩

theorem transfer (room : SoftZone h₀ t' (W.coord word' east) (W.coord word' east+j)) :
    SoftZone h₀ t Z.stop (W.coord word west+j) := by
  intro a old after before
  obtain ⟨z,wit,act,rfl⟩ := Panel.at_ref twin.left.text small pos old
  obtain ⟨early,le⟩ := single.strict link band wit act after
  obtain ⟨v,_,same⟩ := twin.panels wit early
  have live : v.frame.kind≠.passive := by rw [←same.bits];exact act
  have := same.stop
  rw [z.ref_positions.2] at before
  rw [z.ref_kind,same.bits,←v.ref_kind]
  exact room (Panel.known small live)
    (by rw [v.ref_positions.2];omega) (by rw [v.ref_positions.2];omega)

end SingleU
end PanelRead
end
end GSH.Fixture
