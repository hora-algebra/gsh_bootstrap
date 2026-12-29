module

public import GSH.Mixed.Geom.EastDonor
public import GSH.Mixed.Geom.WindowGenuine
public import GSH.Mixed.Geom.WireRestart
public import GSH.Mixed.Geom.RestartSuffix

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
variable {base window₁ : Nat} {tag : S.tag}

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


open EqualEnd Settling
variable {q₁ q₂ q₃ : Nat} {post : Option Nat} {slack : Nat}

open Mixed.Cold.PortPack
variable {t₀ u₀ r₀ : Incidence.Program A M V D b Aux g.d}
    {budget₀ : Nat}

namespace PaidU
variable (paid : PaidU A₀ B o Z (W.coord word west) tag α t' (W.coord word' east))
include paid


theorem trail (link : Group.ToHigh W word B west)
    (band : Trial.EastBand pin word west)
    (twin : TwinSuffix T W word word' west east o o' t t')
    (size : h₀≤80*g.base)
    (fin : A₀.Final) (last : Boundary.AtLast A₀)
    (laws : Laws T)
    (source : EastDonor A₀ t₀ t' i₀ (W.coord word' east) budget₀ (S.east tag).2)
    (room : inwardSpace s g C₀ (PortPack.scope budget₀))
    (new : WellFormed h₀ u₀) (pos : headAt u₀=j₀) :
    Follow.EastTrail A₀ t₀ t' t (Z.left++Z.frame.emit++(cutSeal Z.rest).1)
      (u₀++(cutSeal Z.rest).1) i₀ (W.coord word west) (W.coord word' east)
      Z.stop j₀ budget₀ := by
  have birth := paid.display.reset A₀ size paid.ready.1
  have lower : headAt Z.left≤W.coord word west := by
    have := paid.display.past
    unfold Panel.start at this
    omega
  have fee := Joining.tokenPrice A₀ paid.ready.1 birth.old.text birth.old.valid
  rw [Z.prefix_size] at fee
  obtain ⟨d⟩ := Z.output.display paid.shared.ha
  have e : Z.left++Z.frame.emit=d.pre++d.frame.emit :=
    List.append_cancel_right (Z.text.symm.trans d.eq)
  have old : WellFormed h₀ (Z.left++Z.frame.emit) := by
    rw [e];exact d.prefix_ok.append (.emit d.valid)
  have ne : (cutSeal Z.rest).1≠[] := by
    have z := EqualEnd.present birth.old paid.ready
    cases h : Z.rest with
    | nil => exact (z h).elim
    | cons a t => rw [cutSeal];split <;> simp
  have later := Late.restart fin last old new d.suffix_ok.split.1 ne
  rw [Z.prefix_size,pos] at later


  have guard : Protected R t (Z.left++Z.frame.emit++(cutSeal Z.rest).1)
      (W.coord word west) (Trial.reach g) := by
    refine ⟨⟨_,(cutSeal Z.rest).2,[],?_,(List.append_nil _).symm,?_⟩,twin.power source.power⟩
    · rw [List.append_assoc (Z.left++Z.frame.emit),combined]
      exact Z.text
    change _≤headAt (Z.left++Z.frame.emit++(cutSeal Z.rest).1)
    rw [head_advance,Z.prefix_size]
    exact paid.before_seal link band twin size source.edge
  refine ⟨source.old,source.donor,source.entry,source.fee,paid.shared,size,laws,
    ⟨_,_,_,_,_,_,_,twin,rfl,rfl⟩,
    fun _ => paid.display.subsequent link band twin size A₀.length_pos,
    paid.display.near,?_,guard.inward fin room paid.ready.1 later.old (Nat.le_refl _),later⟩
  have := (A₀.line t).ordered s.δ lower
  omega

end PaidU
end PanelRead
end
end GSH.Fixture
