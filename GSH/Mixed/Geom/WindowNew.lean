module

public import GSH.Mixed.Geom.WindowSeal

@[expose] public section

/-! Complete U settlement window on the first episode after a
synthetic hard. This interface includes the original physical
high goal chosen for every eligible visit. -/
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

theorem born
    (fit : Almanac.Sufficient k.lens A₀)
    (last : Boundary.AtLast A₀) (fin : A₀.Final) (size : h₀≤80*g.base)
    (table : Recipient A₀ t' b₀ q₁ (S.east tag) post slack)
    (long : 121≤p.L.H) (eq : q₁+c₀=q₂+b₀)
    (early : q₂≤Z.stop+headAt (cutSeal Z.rest).1)
    (shift : q₂+(Cove.restart T h₀ Z.frame).output=q₃+Z.stop) :
    let z := Cove.restart T h₀ Z.frame
    let t₂ := Cove.play T h₀ Z.frame Z.rest
    z.Alone h₀ t₂ ∧ Receipt A₀ S t₂ z (S.east tag) ∧
      WindowOffer A₀ t₂ (A₀.uFirst S t₂ z.output) q₃ (S.east tag) post := by
  have birth := paid.display.reset A₀ size paid.ready.1
  have brief := paid.window table (by omega) eq
  exact ⟨birth.single paid.display.alone,
    birth.offered last fin (paid.exact fit) long brief shift early⟩

end PaidU

namespace PaidU
variable (paid : PaidU A₀ B o Z (W.coord word west) tag α t' (W.coord word' east))
include paid

theorem synthetic
    (fit : Almanac.Sufficient k.lens A₀)
    (last : Boundary.AtLast A₀) (fin : A₀.Final) (size : h₀≤80*g.base)
    (link : Group.ToHigh W word B west)
    (band : Trial.EastBand pin word west)
    (twin : TwinSuffix T W word word' west east o o' t t')
    (table : Recipient A₀ t' (W.coord word' east) q₁ (S.east tag) post slack)
    (long : 121≤p.L.H) (soft : SoftZone h₀ t' (W.coord word' east) q₁) :
    let z := Cove.restart T h₀ Z.frame
    let t₂ := Cove.play T h₀ Z.frame Z.rest
    ∃ q₃, q₁+W.coord word west+z.output=q₃+W.coord word' east+Z.stop ∧
      z.Alone h₀ t₂ ∧ Receipt A₀ S t₂ z (S.east tag) ∧
      WindowOffer A₀ t₂ (A₀.uFirst S t₂ z.output) q₃ (S.east tag) post := by
  intro z t₂
  let q₂ := q₁-W.coord word' east+W.coord word west
  have eq : q₁+W.coord word west=q₂+W.coord word' east := by
    have := table.later
    unfold q₂
    omega
  have early := paid.before_demand link band twin size table (by omega) eq soft
  let q₃ := q₂-Z.stop+z.output
  have shift : q₂+z.output=q₃+Z.stop := by
    have := (paid.earliest (by omega) table eq).1
    unfold q₃
    omega
  exact ⟨q₃,by omega,paid.born fit last fin size table long eq early shift⟩

end PaidU
end PanelRead
end
end GSH.Fixture

