module

public import GSH.Rejoin.First
public import GSH.Boundary.Meeting
public import GSH.Service.Signs

@[expose] public section

/-! Late visits after a splice. A literal common tail discharges the
two directions of the forced-site comparison once the cuts are past. -/
set_option autoImplicit false
namespace GSH.Later
open Mixed Mixed.Cold Mixed.Geom Mixed.Geom.Tape Mixed.PacketSpec Avoider Recall
open scoped Classical
noncomputable section
variable {A M V Y H E : Type} {T : Action A M V} {p : Param}
    {s : GSH.Sites.Scale} {g : RawScale} {R : Raw A g} {C : Code A M}
    {d L i j q r k z n : Nat} {F : Almanac T R s C L Y}
    {K : Dispatch.Service T p} {P : Pinning.Config E K.n K.τ}
    {S : Dispatch.Station K P} {t u : Tape A M Y g.d}
    {x y e : Int}
variable {b a : Nat}
open GSH.Survey GSH.Startup
variable {area : Nat} {W : Control R} {w : Word A} {o : Run A → Prior → Y}
    {U : Panel W w T t}
open Dispatch Terminal
variable {J I Z : Type} {a₀ : Beacon.Tables p} {l₀ c₀ : Nat}
    {D : Beacon.Ports a₀ l₀} {γ : Orbit.Lamp A}
    {C₀ : Necklaces.Equipment S D γ.Q} {π : CountClock.Plan J H S.tag}
    {N : CountClock.Machine π I Z c₀} {B : Circuit γ C₀ N} {ρ : CountClock.Pitch π}
    {j₀ u₀ : Int} {E₀ : Terminal.Early γ C₀}
variable {ν : Int} {f : High.Line A} {table : Y → Intervals.Table s S}
variable {c : Sample A M Y s g} {v : Terminal.Survey A}
open Mix.Tiles
open High Mix.Period
variable {C₁ : Wiring.Harness C₀ π} {h₀ h₁ : S.tag} {opt : Option S.tag}
  {β x₁ x₂ : Int} {family : High.Family K.n}

variable {b₀ n₂ : Nat} {ha : WellFormed L t} {P₀ : Pins W}
    {ι : Type}

variable {d₁ i' j' q' r' n' a' b' n₁ k₁ k₂ : Nat}
  {w' : Word A} {o' : Run A → Prior → Y} {hb : WellFormed L u}
  {v' : Terminal.Survey A} {c' : Sample A M Y s g}
  {f' : High.Line A} {x' y' z₁ z₂ β' : Int}
variable {e' : Int} {α α' : Int}

open Boundary GSH.Sites Rejoin Assimilation
variable {B₂ : Basis A M Y g.d} {rad cap₀ : Nat} {stride : Int}

structure After (F : Almanac T R s C L Y) (t u : Tape A M Y g.d)
    (j j' : Nat) : Prop extends Boundary.Suffix F t u j j' where
  together : ∃ k, k≤s.R ∧ Tape.Together t u j j' k

namespace After
variable (h : After F t u j j')
include h

theorem symm : After F u t j' j :=
  ⟨h.toSuffix.symm,let ⟨k,b,v⟩ := h.together;⟨k,b,v.symm⟩⟩

theorem forward : Boundary.Forward (F.actual t h.ha) (F.actual u h.hb) j j' := by
  intro n late p due
  obtain ⟨k,b,v⟩ := h.together
  obtain ⟨q,_,_,_,_,_,a⟩ := v.port (i:=n) (by have := F.space.facts;omega) p
  exact ⟨q,a.mp due⟩

theorem close : Boundary.Close F t u j j' :=
  ⟨h.toSuffix,h.forward,h.symm.forward⟩

theorem stop : F.stop t+j'=F.stop u+j := h.shield.stop

theorem full : headAt t+j'=headAt u+j := h.shield.full

theorem past (late : s.δ+200*s.R≤n) :
    ((F.line t).suffix j).Common ((F.line u).suffix j') n := by
  have rel := h.toSuffix.right late
  refine ⟨rel.stop,?_,fun k a _ => h.close.post (by omega),rel.threshold,rel.delay⟩
  intro i k small
  exact rel.read i (Nat.le_trans (Nat.le_of_lt (((F.line t).suffix j).ahead n)) k) small

theorem step (late : s.δ+200*s.R≤n) :
    (F.line t).next (j+n)+j'=(F.line u).next (j'+n)+j := by
  have a : j≤(F.line t).bound := h.shield.left
  have b : j'≤(F.line u).bound := h.shield.right
  rw [Recall.Line.next_suffix a,Recall.Line.next_suffix b,(h.past late).successor (Nat.le_refl n)]
  omega

theorem ok (delay : 12*s.δ≤n) (S : Station K P) :
    F.highOK S t (j+n) ↔ F.highOK S u (j'+n) := by
  have late : s.δ+200*s.R≤n := by have := F.space.large;omega
  have site : (F.line t).site (j+n)=(F.line u).site (j'+n) := h.shield.site late
  have := h.step late
  have : (F.line t).bound+j'=(F.line u).bound+j := h.stop
  constructor
  · rintro ⟨_,⟨l,z₀⟩,a,b,_⟩
    exact ⟨h.hb,⟨by omega,site.symm.trans z₀⟩,by omega,by omega,rfl⟩
  rintro ⟨_,⟨l,z₀⟩,a,b,_⟩
  exact ⟨h.ha,⟨by omega,site.trans z₀⟩,by omega,by omega,rfl⟩

theorem scalar (late : s.R≤n) :
    (F.chart t).scalar (j+n)+j'=(F.chart u).scalar (j'+n)+j :=
  h.shield.toParallel.scalar (P:=F.P) (o:=F.o t) (o':=F.o u) rfl rfl h.rel late

theorem zeta (late : s.R≤n) : F.zeta t (j+n)=F.zeta u (j'+n) := by
  have := h.scalar late;unfold Almanac.zeta;omega

theorem between_eq (delay : 12*s.δ≤n) :
    between t (j+n) ((F.line t).next (j+n))=between u (j'+n) ((F.line u).next (j'+n)) := by
  obtain ⟨k,l,a⟩ := h.together
  have := F.space.facts;have := F.space.large
  have := h.step (n:=n) (by omega)
  have := (F.line t).next_adv (j+n)
  let y := (F.line t).next (j+n)-j
  have b := shared a (d:=n) (n:=y) (by omega) (by unfold y;omega)
  rwa [show j+y=(F.line t).next (j+n) by unfold y;omega,
    show j'+y=(F.line u).next (j'+n) by unfold y;omega] at b

end After
end
end GSH.Later
