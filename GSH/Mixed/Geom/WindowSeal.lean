module

public import GSH.Mixed.Geom.WindowReal

@[expose] public section

/-! Establish room for the requested payment before the next hard
seal, using only the absence of intervening hard outputs on the
high donor. -/
set_option autoImplicit false
namespace GSH.Settling
open Mixed Mixed.Cold
open Geom Geom.Tape Avoider GSH.Recall GSH.Incidence GSH.Mixed.PacketSpec
open scoped Classical
noncomputable section

variable {α M V Aux : Type} {p : Param} {U : GSH.Beacon.Tables p} {n b L : Nat}
  {D : GSH.Beacon.Ports U n} {g : RawScale} {T : Action α M V}
  {R : Raw α g} {s : GSH.Sites.Scale} {C : Code α M}
  {F : Almanac T R s C L (Record D M V b Aux)}
  {a a' c c' z z' : PortRef α M V D b Aux g.d}
  {t u v w l r : Incidence.Program α M V D b Aux g.d}
  {x y i j k q h₀ d i' j' : Nat}

open GSH.Dispatch
variable {E : Type} {K : Dispatch.Service T p}
    {P : Pinning.Config E K.n K.τ}
    {S : Station K P} {I : Type} {num step : Int}
    {reg : Pilot.Registry I num S.F.N}

open Journal
variable {π π' : Journal α M (Record D M V b Aux) g.d}
variable {ahead : Out p M V} {post : Option Nat}


theorem before_last (one : One t) (known : a.Known L t)
    (earlier : a.output<headAt t) : a.kind.hard=false := by
  obtain ⟨l,f,r,act,_,hi,data⟩ := known
  apply Bool.eq_false_iff.mpr
  intro hard
  rw [PortRef.kind,←data] at hard
  change f.kind.hard at hard
  apply one
  refine ⟨l++f.emit,r,act.text,?_,?_⟩
  · rw [seals_append,Frame.seals_emit,ite_eq_left hard]
    omega
  rintro rfl
  rw [act.text,List.append_nil,←hi] at earlier
  simp [headAt,endAt] at earlier

theorem before_offer (one : One t)
    (end₀ : q≤headAt t) : SoftZone L t y q :=
  fun _ k _ lt => before_last one k (Nat.lt_of_lt_of_le lt end₀)

end
end GSH.Settling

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
variable (paid : PaidU A₀ B o Z (W.coord word west) tag α t' (W.coord word' east))
include paid

theorem before_demand
    (link : Group.ToHigh W word B west)
    (band : Trial.EastBand pin word west)
    (twin : TwinSuffix T W word word' west east o o' t t')
    (small : h₀≤80*g.base)
    (table : Recipient A₀ t' (W.coord word' east) q₁ (S.east tag) post slack)
    (long : 1≤p.L.H) (eq : q₁+W.coord word west=q₂+W.coord word' east)
    (soft : SoftZone h₀ t' (W.coord word' east) q₁) :
    q₂≤Z.stop+headAt (cutSeal Z.rest).1 := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le table.later
  have h := paid.display.transfer link band twin small A₀.length_pos soft
  have end₀ := (paid.earliest long table eq).2
  rw [show W.coord word west+m=q₂ by omega] at h
  obtain ⟨d⟩ := Z.output.display paid.shared.ha
  have e : SoftZone h₀ (Z.left++Z.frame.emit++Z.rest) (headAt (Z.left++Z.frame.emit))
      q₂ := by
    rw [Z.prefix_size]
    exact Z.text ▸ h
  rw [Z.text] at end₀
  have f := e.cut d.suffix_ok A₀.length_pos end₀
  rw [Z.prefix_size] at f
  exact f

end PaidU
end PanelRead
end
end GSH.Fixture

