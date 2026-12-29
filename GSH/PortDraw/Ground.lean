module

public import GSH.PortDraw.Markers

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


open GSH.Joining GSH.Relocation PortFront
variable {Post Fields : Type} {Q₀ : Inquiry (Symbol A M (Incidence.Record D M V b Aux) g.d) Fields V}
    {read : Q₀.Reader} {door : Interface read Post}
    {wd wa w₂ : Wire A M (Incidence.Record D M V b Aux) Post g.d}
    {E₁ : Ledger A₀} {hist : Replacement p}
    {table₀ : Incidence.Record D M V b Aux → Intervals.Table s S} {ν : Int}
    {ready : Geom.West.Ready S s (r.circuit N).step} {laws : Laws T}
    {base₀ ref₀ : Nat} {bill : V}
    {gate₀ : D.E.Coarse L.k}
open GSH.Bridging
local notation "team₀" => team A₀ (r.circuit N) table₀ ν ready laws base₀
local notation "rows₀" => listAt E₁ budget₀ t₀ i₀ hist ref₀

namespace PaidU
variable (paid : PaidU A₀ B o Z (W.coord word west) tag α t' (W.coord word' east))
    (text : Wire.bare wa=t)
    (tail : ∃ u, wa=u++w₂)
    (suffix : w₂.bare=Z.rest)
    (fit : Almanac.Sufficient k.lens A₀)
    (last : Boundary.AtLast A₀) (fin : A₀.Final) (size : h₀≤80*g.base)
    (link : Group.ToHigh W word B west)
    (band : Trial.EastBand pin word west)
    (twin : TwinSuffix T W word word' west east o o' t t')
    (table : Recipient A₀ t' (W.coord word' east) q₁ (S.east tag) post slack)
    (long : 121≤p.L.H) (soft : SoftZone h₀ t' (W.coord word' east) q₁)
    (source : EastDonor A₀ t₀ t' i₀ (W.coord word' east) (PortPack.budget p budget₀ E₁.radius)
      (S.east tag).2)
    (room : inwardSpace s g C₀ (PortPack.scope (PortPack.budget p budget₀ E₁.radius)))
    (voice : E₁.voice=A₀.voices U (team A₀ (r.circuit N) table₀ ν ready laws base₀).prompt)
    (long₀ : 21≤E₁.times.near)
include paid text tail suffix fit last fin size link band twin table long soft source room voice long₀

set_option maxHeartbeats 2000000 in
theorem keep
    (back : Backing team₀ E₁ door wd (W.coord word' east) q₁ (S.east tag) post bill)
    (h : ∃ ls ts wc k n₀, Labels.Assigned A₀ Prod.fst ls ts wd wa wc
      (W.coord word' east) (W.coord word west) k n₀)
    (lit : LitU A₀ (B:=L) gate₀ rows₀ ((W.coord word west:Int)-W.coord word' east)
      (W.coord word west) t) :
    Kept team₀ E₁ k.lens (B:=L) gate₀ budget₀ door w₂ Z.frame bill := by
  refine ⟨_,_,_,_,_,_,_,_,_,Z.left,back,h,?_,paid.exact fit,?_,lit,paid.display.near,?_,?_⟩
  · obtain ⟨brief,j,disp⟩ := paid.display.display
    refine ⟨B.y,j,brief,?_⟩
    have eq : Z.frame.q.val=B.run.q := (Z.ok.frame_q).trans (congrArg Run.q paid.display.run)
    rw [eq]
    exact disp
  · rw [suffix]
    exact (paid.display.reset A₀ size paid.ready.1).old
  · intro _
    exact paid.marked text tail suffix fit last fin size link band twin table long soft
      source room voice long₀
  intro b r good
  exact paid.normal text tail suffix fit last fin size link band twin table long soft
    source room voice long₀ b good

end PaidU
end PanelRead
end
end GSH.Fixture
