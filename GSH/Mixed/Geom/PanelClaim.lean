module

public import GSH.Mixed.Geom.PanelBadge

@[expose] public section

/-! Identify the high origin recovered by a V record. For the long
case its signed offset is exact. For a brief count the genuine origin
is one of the possible names at the measured position, so the
uniqueness lemma suffices. -/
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

namespace PhysicalWest

theorem names (west : PhysicalWest N pin word s base a₀ tag)
    (actual : SingleV k B o Z h₀ c₀ β brief issued)
    (link : Group.ToLow W word a₀ B) (band : Trial.WestBand pin word a₀)
    (port : Portage A₀ pin word' word o t' t i₀ a₀ c₀)
    (ready : West.Ready S s (r.circuit N).step)
    (small : seamMargin W≤s.R) (pos : c₀+base=i₀+a₀) :
    West.Names S (r.circuit N).reg (r.circuit N).step s (A₀.line t) c₀ i₀ tag := by
  cases west with
  | direct _ arm cut =>
    exact West.Names.direct ready (A₀.measured _ port.new) port.site port.live arm (by omega)
  | moved phase _ onset _ _ _ _ _ arm expo cut lift =>
    have := port.strict
    have := port.far
    have origin : (i₀:Int)+a₀=Z.fromRight B.x+base := by
      rw [actual.atCut]
      omega
    exact West.shifted (B:=A₀.actual t port.new) (i:=base)
      actual.receiver link actual.actual actual.run port.site port.live
      origin actual.atCut arm phase band.cover
      (by omega) onset small expo cut (by omega) ⟨_,lift⟩

theorem offset (read : Almanac.ExposedV k.lens Z.ref c₀ B.x B.run.q i brief)
    (cap : k.cap≤b) (first : B.first R=a₀) (pos : c₀+base=i₀+a₀)
    (lead : γ.lead=(base:Int)-B.run.start R) :
    (i₀:Int)=Z.ref.left+(origin b γ).offset := by
  rw [origin_offset cap,lead]
  have := read.actual
  rw [←Int.natCast_mul] at this
  rw [Group.Good.left_length] at first
  omega

theorem short (west : PhysicalWest N pin word s base a₀ tag)
    (actual : SingleV k B o Z h₀ c₀ β (some B.x) none)
    (link : Group.ToLow W word a₀ B) (band : Trial.WestBand pin word a₀)
    (port : Portage A₀ pin word' word o t' t i₀ a₀ c₀)
    (ready : West.Ready S s (r.circuit N).step) (fit : Almanac.Sufficient k.lens A₀)
    (width : b≤h₀) (small : seamMargin W≤s.R) (pos : c₀+base=i₀+a₀) :
    A₀.vData S (r.circuit N).reg (r.circuit N).step t Z.ref.output=
      some (T.act (S.read tag).1.claim (prod T (between t i₀ (Z.ref.haltAt s)))) := by
  obtain ⟨_,read⟩ := actual.display
  exact read.short_source fit ready width port.new actual.alone.1.1
    (west.names actual link band port ready small pos) rfl

theorem long (actual : SingleV k B o Z h₀ c₀ β none (some (origin b γ)))
    (port : Portage A₀ pin word' word o t' t i₀ a₀ c₀)
    (cap : k.cap≤b) (first : B.first R=a₀) (pos : c₀+base=i₀+a₀)
    (same : γ.tag=tag) (lead : γ.lead=(base:Int)-B.run.start R) (near : -(s.δ:Int)≤γ.lead) :
    A₀.vData S (r.circuit N).reg (r.circuit N).step t Z.ref.output=
      some (T.act (S.read tag).1.claim (prod T (between t i₀ (Z.ref.haltAt s)))) := by
  obtain ⟨_,read⟩ := actual.display
  have eq := read.long_source (S:=S) (F:=A₀) (r.circuit N).reg (r.circuit N).step
    port.new actual.alone.1.1 port.site (by have := port.far;omega) rfl actual.source
    (offset read cap first pos lead) (by rw [origin_offset cap];exact near)
  rw [origin_claim,same] at eq
  exact eq

end PhysicalWest
end PanelRead
end
end GSH.Fixture
