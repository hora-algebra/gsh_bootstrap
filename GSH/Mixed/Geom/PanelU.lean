module

public import GSH.Mixed.Geom.PanelAim

@[expose] public section

/-! A single U together with an arbitrary launched high receipt.
The public destination and the visible position are recovered at
their true values, through the common suffix of the two inputs. -/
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


structure PaidU (A₀ : Almanac T R s C₀ h₀ (Incidence.Record D M V b Aux))
    (B : Group A) (o : Run A → Prior → Incidence.Record D M V b Aux)
    (Z : Panel W word T t) (c₀ : Nat) (tag : S.tag) (α : k.Opening)
    (t' : Incidence.Program A M V D b Aux g.d) (b₀ : Nat) : Prop where
  display : SingleU k B o Z h₀ c₀ α
  paid : A₀.uData S t Z.ref.output=some (S.east tag)
  start : A₀.uFirst S t Z.ref.output=A₀.aim t c₀ (S.east tag).2
  ready : A₀.uReady S t Z.ref.output
  shared : Boundary.Suffix A₀ t t' c₀ b₀
  same : A₀.uFirst S t Z.ref.output+b₀=A₀.aim t' b₀ (S.east tag).2+c₀

theorem SingleU.claim (actual : SingleU k B o Z h₀ c₀ α)
    (fit : Almanac.Sufficient k.lens A₀)
    (st : Startup.Range A₀ (r.circuit N)) (delay : 0≤A₀.P.program.delay)
    (pair : Boundary.Suffix A₀ t t' c₀ b₀)
    (seen : Circuit.Receiver S (A₀.grid t') b₀ tag y)
    (live : A₀.aim t' b₀ (S.east tag).2<(A₀.line t').bound) :
    PaidU A₀ B o Z c₀ tag α t' b₀ := by
  obtain ⟨_,_,read⟩ := actual.display
  obtain ⟨paid,start,ready⟩ := read.receipt fit pair.ha actual.alone.1.1
    (named_again st delay pair seen) (aim_live pair live)
  exact ⟨actual,paid,start,ready,pair,by rw [start];exact aim_same pair _⟩

theorem paid_u
    (low : LowLeft N W H₀ B l α) (data : PanelRead N W witness o)
    (fit : Almanac.Sufficient k.lens A₀) (size : h₀≤80*g.base) (positive : 0<h₀)
    (st : Startup.Range A₀ (r.circuit N)) (delay : 0≤A₀.P.program.delay)
    (last : Boundary.AtLast A₀) (hard : A₀.Final)
    (wf : WellFormed h₀ t) (wf' : WellFormed h₀ t')
    (text : t=W.project (H₀.join rawPad rawTail) T o)
    (donor : t'=W.project (H₁.apply rawTail) T o')
    (pads : Iter R.pad rawPad) (east : Trial.East R H₁ rawTail)
    (high : Trial.Band pin H₁) (offer : OffersEast N W H₁.word H₁.b)
    (values : Copies W (H₀.join rawPad rawTail) (H₁.apply rawTail)
      (H₀.resume rawPad) H₁.b o o')
    (seen : Circuit.Receiver S (A₀.grid t') (W.coord (H₁.apply rawTail) H₁.b) tag y)
    (live : A₀.aim t' (W.coord (H₁.apply rawTail) H₁.b) (S.east tag).2<(A₀.line t').bound) :
    ∃ (B' : Group A) (Z : Panel W (H₀.join rawPad rawTail) T t),
      Trial.WestLow W (H₀.join rawPad rawTail) H₀.a B B' ∧
      Group.ToHigh W (H₀.join rawPad rawTail) B' (H₀.resume rawPad) ∧
      TwinSuffix T W (H₀.join rawPad rawTail) (H₁.apply rawTail)
        (H₀.resume rawPad) H₁.b o o' t t' ∧
      PaidU A₀ B' o Z (W.coord (H₀.join rawPad rawTail) (H₀.resume rawPad))
        tag α t' (W.coord (H₁.apply rawTail) H₁.b) := by
  obtain ⟨_,lit,B',Z,span,link,actual⟩ :=
    data.spliced_u fit size positive text pads east low high offer
  have twin := high.twin east (H₀.given rawPad rawTail H₁ pin.covariant) lit donor values
  have pair := Boundary.from_twin last hard wf wf' size
    (by rw [hard];exact lit.available size A₀.space) twin
  exact ⟨B',Z,span,link,twin,actual.claim fit st delay pair seen live⟩

end PanelRead
end
end GSH.Fixture
