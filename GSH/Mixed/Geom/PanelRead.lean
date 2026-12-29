module

public import GSH.Mixed.Geom.DeepMemory
public import GSH.Observatory.Tick
public import GSH.Service.Incoming
public import GSH.Ages.Single

@[expose] public section

/-! Reading a true indexed low label on a concrete geometric
panel. The auxiliary data may contain further recurrence
information without changing any single-incidence conclusion. -/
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


structure PanelRead (N : r.System Y c) (W : Geom.Control R)
    (f : Defaults D M V) (o : Run A → Prior → Incidence.Record D M V b Aux) : Prop where
  raw : Counter.Fits N.s g
  kind : ∀ n, W.kind n=N.table.kind n
  count : (W.C:Int)=N.s.C
  early : 2*(W.pre:Int)≤r.plan.Z
  saved : ∀ F p, o F p=(Reading.direct N (F.count R)).payload b F.q f (o F p).extra

namespace PanelRead

theorem area (P : Area k) (N : r.System Y c) (reserve : Nat) (letter : A)
    (s : GSH.Sites.Scale) (f : Defaults D M V) (b : Nat) :
    PanelRead N (P.control N reserve letter) f
      (Highlights.labels N s f b (P.chart N reserve letter)) := by
  refine ⟨ground_fits N reserve,P.kind N reserve letter,?_,?_,fun _ _ => rfl⟩
  · exact Int.toNat_of_nonneg (Int.le_of_lt N.s.cp)
  · change 2*(P.pre:Int)≤k.Z
    have := P.bounded
    have := e.positive
    omega

theorem seated (seat : Startup.Seated W A₀ (r.circuit N))
    (s : GSH.Sites.Scale) (f : Defaults D M V) (b : Nat) :
    PanelRead N W f (Highlights.labels N s f b R) :=
  ⟨seat.raw,seat.kind,seat.count.symm,seat.earlyLeft,fun _ _ => rfl⟩

variable (data : PanelRead N W witness o)
include data

theorem packet (act : Z.Actual o) :
    Z.ref.saved=(Reading.direct N (Z.run.count R)).payload b Z.run.q witness Z.data.extra := by
  obtain ⟨_,_,h⟩ := act
  rw [Z.ref_saved,h.recorded]
  exact data.saved _ _

theorem flags :
    Z.ref.kind.left=(Reading.direct N (Z.run.count R)).names.left.isSome ∧
    Z.ref.kind.right=(Reading.direct N (Z.run.count R)).names.right.isSome := by
  rw [Z.ref_kind,Z.bits.1,data.kind]
  exact ⟨Reading.left_flag _ _,Reading.right_flag _ _⟩

end PanelRead
end
end GSH.Fixture

