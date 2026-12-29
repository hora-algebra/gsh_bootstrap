module

public import GSH.Follow.Later
public import GSH.Later.Signs

@[expose] public section

/-! Later visit on two high continuations without an agreement of the
first high labels. A hidden edge can create different compulsory posts
before a first visit. At and after that visit strict panels suffice. -/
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


structure DaySite (F : Almanac T R s C L Y) (t u : Tape A M Y g.d)
    (j j' n : Nat) : Prop extends Boundary.Suffix F t u j j' where
  short : L≤80*g.base
  laws : Laws T
  pair : ∃ (W : Control R), ∃ w w' a b o o',
    TwinSuffix T W w w' a b o o' t u ∧ W.coord w a=j ∧ W.coord w' b=j'
  here : Alive (F.line t) (j+n)
  delay : s.δ+200*s.R≤n

namespace DaySite
variable (h : DaySite F t u j j' n)
include h

theorem symm : DaySite F u t j' j n := by
  obtain ⟨_,_,_,_,_,_,_,p,l,r⟩ := h.pair
  have eq : (F.line t).site (j+n)=(F.line u).site (j'+n) := h.shield.site h.delay
  have bound : (F.line t).bound+j'=(F.line u).bound+j := h.shield.stop
  exact ⟨h.toSuffix.symm,h.short,h.laws,⟨_,_,_,_,_,_,_,p.symm,r,l⟩,
    ⟨by have := h.here.1;omega,eq.symm.trans h.here.2⟩,h.delay⟩

theorem required (live : j+n<k+s.δ+3*s.R) (eq : k+j'=r+j)
    (y : Tape.compulsory T R s t k) : Tape.compulsory T R s u r := by
  obtain ⟨W,w,w',a,a',o,o',p,rfl,rfl⟩ := h.pair
  obtain ⟨x,status,trim,value,rest,out,right,soft,pos⟩ := y.exact h.ha F.space
  obtain ⟨U,act,end₀,st,tr,_,tail⟩ := Panel.at_out p.left.text out
  have active : U.frame.kind≠.passive := by
    rw [←st]; exact (Kind.sides _).mpr (Or.inr right)
  rw [end₀,tr,tail] at pos
  have old := U.installed (A:=F.actual _ h.ha) rfl h.short active
  have event : W.coord w a+n<Geom.post s U.left U.frame U.rest := by
    change _<locate U.stop U.frame.endTrim U.rest+s.δ+3*s.R
    rwa [←pos]
  have first : W.coord w a+n≤U.stop := by
    apply Nat.le_of_not_gt
    intro v₀
    exact old.void (Nat.le_trans (Nat.le_of_lt (Nat.lt_trans old.slot_before.1
      old.slot_before.2.1)) (Nat.le_of_lt v₀)) event h.here.2
  have future := strict h.ha act h.here.2 h.here.1 (a:=a) (by have := h.delay;omega) (by omega)
  obtain ⟨Z,_,same⟩ := p.panels act future
  have hit : Z.frame.kind≠.passive := by rw [←same.bits];exact active
  have later := Z.installed (A:=F.actual _ h.hb) rfl h.short hit
  have loc : r=locate Z.stop Z.frame.endTrim Z.rest := by
    have := same.stop
    rw [same.endTrim,same.rest] at pos
    unfold locate at *
    omega
  rw [loc]
  apply later.compulsory.mpr
  rw [←same.bits,←st]
  exact ⟨right,soft⟩

theorem later (late : n<k) (v : (F.line t).post (j+k)) : (F.line u).post (j'+k) := by
  obtain ⟨z,yes,whereAt⟩ := ((F.actual _ h.ha).post _).mp v
  unfold GSH.Sites.place at whereAt
  have := h.delay
  refine ((F.actual _ h.hb).post _).mpr ⟨j'+(z-j),?_,by unfold GSH.Sites.place;omega⟩
  exact h.required (by omega) (by omega) yes

theorem after (late : n<k) : (F.line t).post (j+k)=(F.line u).post (j'+k) :=
  Bool.eq_iff_iff.mpr ⟨h.later late,h.symm.later late⟩

end DaySite
end
end GSH.Follow
