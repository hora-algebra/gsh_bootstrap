module

public import GSH.Mixed.Geom.WindowBirth
public import GSH.Mixed.Geom.SoftPaid

@[expose] public section

/-! On an actual low-to-high join the public announcement
addresses the high donor's options on the original tape. -/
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
namespace PaidU
variable (paid : PaidU A₀ B o Z c₀ tag α t' b₀)
include paid

theorem window
    (table : Recipient A₀ t' b₀ q₁ (S.east tag) post slack)
    (long : 1≤p.L.H) (eq : q₁+c₀=q₂+b₀) :
    WindowOffer A₀ t (A₀.uFirst S t Z.stop) q₂ (S.east tag) post := by
  have live : A₀.aim t' b₀ (S.east tag).2<A₀.stop t' := by
    have before : A₀.uFirst S t Z.ref.output<A₀.stop t := paid.ready.2.2
    have stop := paid.shared.shield.stop
    have same := paid.same
    change A₀.stop t+b₀=A₀.stop t'+c₀ at stop
    omega
  have all := table.window rfl live
  rw [←Z.ref_positions.2]
  exact all.shift paid.shared.symm long rfl paid.start eq

theorem earliest (long : 1≤p.L.H)
    (table : Recipient A₀ t' b₀ q₁ (S.east tag) post slack)
    (eq : q₁+c₀=q₂+b₀) :
    Z.stop<q₂ ∧ q₂≤headAt t := by
  have offer := paid.window table long eq
  have low := offer.later paid.shared.ha long
  have late := A₀.u_strict S paid.ready
  rw [Z.ref_positions.2] at late
  have actual : q₂<A₀.stop t := (offer.charge paid.shared.ha).1.1
  have := A₀.within _ paid.shared.ha
  omega

theorem short (long : 121≤p.L.H)
    (table : Recipient A₀ t' b₀ q₁ (S.east tag) post slack)
    (eq : q₁+c₀=q₂+b₀)
    (fin : A₀.Final) (ok : WellFormed h₀ (cutSeal t).1)
    (full : q₂≤headAt (cutSeal t).1) :
    WindowOffer A₀ (cutSeal t).1 (A₀.uFirst S (cutSeal t).1 Z.stop) q₂ (S.east tag) post := by
  have offer := paid.window table (by omega) eq
  have seen : SamePast t (cutSeal t).1 q₂ := Joining.first_past full
  have low := offer.later paid.shared.ha (by omega)
  have ready := paid.ready
  rw [Z.ref_positions.2] at ready
  have on : A₀.Announced S t (cutSeal t).1 Z.stop :=
    ⟨ready,ok,seen.shorter (Nat.le_of_lt low),Nat.lt_of_le_of_lt (Nat.le_of_lt low)
      (fin.shared paid.shared.ha ok seen (offer.charge paid.shared.ha).1).other⟩
  rw [←on.first]
  exact offer.cut paid.shared.ha ok fin long seen

end PaidU
end PanelRead
end
end GSH.Fixture


