module

public import GSH.Follow.Trim
public import GSH.Later.After

@[expose] public section

set_option autoImplicit false
namespace GSH.Follow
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
variable {U' : Panel W w' T u} {Z₀ : Panel W w T t} {Z₁ : Panel W w' T u}

structure Continued (F : Almanac T R s C L Y) (t u : Tape A M Y g.d)
    (j j' : Nat) : Prop extends Boundary.Close F t u j j' where
  short : L≤80*g.base
  laws : Laws T
  pair : ∃ (W : Control R), ∃ w w' a b o o',
    TwinSuffix T W w w' a b o o' t u ∧ W.coord w a=j ∧ W.coord w' b=j'

namespace Continued
variable (h : Continued F t u j j')
include h

theorem symm : Continued F u t j' j := by
  obtain ⟨_,_,_,_,_,_,_,p,l,r⟩ := h.pair
  exact ⟨Rejoin.symm h.toClose,h.short,h.laws,_,_,_,_,_,_,_,p.symm,r,l⟩

theorem tail : Tail T R t u j j' := by
  obtain ⟨_,_,_,_,_,_,_,p,rfl,rfl⟩ := h.pair
  exact twin h.laws p

theorem stop : F.stop t+j'=F.stop u+j := h.shield.stop

theorem full : headAt t+j'=headAt u+j := h.shield.full

theorem past (late : s.δ+200*s.R≤n) :
    ((F.line t).suffix j).Common ((F.line u).suffix j') n := by
  have rel := h.toSuffix.right late
  refine ⟨rel.stop,?_,fun k a _ => h.toClose.post (by omega),rel.threshold,rel.delay⟩
  intro i k small
  exact rel.read i (Nat.le_trans (Nat.le_of_lt (((F.line t).suffix j).ahead n)) k) small

theorem step (late : s.δ+200*s.R≤n) :
    (F.line t).next (j+n)+j'=(F.line u).next (j'+n)+j := by
  have a : j≤(F.line t).bound := h.shield.left
  have b : j'≤(F.line u).bound := h.shield.right
  rw [Recall.Line.next_suffix a,Recall.Line.next_suffix b,(h.past late).successor (Nat.le_refl n)]
  omega

theorem ok (delay : s.δ+200*s.R≤n) (S : Station K P) :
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

theorem total_eq (late : s.δ+200*s.R≤n) : total F t (j+n)=total F u (j'+n) := by
  have := F.space.facts
  have := h.step late
  have := (F.line t).next_adv (j+n)
  let y := (F.line t).next (j+n)-j
  have b := h.tail.product n y (by omega) (by unfold y;omega)
  unfold total
  rwa [show j+y=(F.line t).next (j+n) by unfold y;omega,
    show j'+y=(F.line u).next (j'+n) by unfold y;omega] at b

theorem letters_eq (late : s.δ+200*s.R≤n) (ok : F.highOK S t (j+n)) :
    letters (between t (j+n) ((F.line t).next (j+n)))=
      letters (between u (j'+n) ((F.line u).next (j'+n))) := by
  have := h.step late
  have := (F.line t).next_adv (j+n)
  have ht := F.inside ok.1 ok.2.2.2.1
  have := h.tail.lengths
  let y := (F.line t).next (j+n)-j
  have b := plain_tail h.tail.words (d:=n) (n:=y) (by unfold y;omega)
    (by unfold y;omega) (by unfold y;omega)
  rwa [show j+y=(F.line t).next (j+n) by unfold y;omega,
    show j'+y=(F.line u).next (j'+n) by unfold y;omega] at b

end Continued
end
end GSH.Follow
