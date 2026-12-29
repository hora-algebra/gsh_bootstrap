module

public import GSH.Mixed.Geom.DayData
public import GSH.Mixed.Geom.RenewWinner

@[expose] public section

/-! Disclose every subsequent high response through the receipt.
There is no last-block restriction here. The extra charged margin
covers a full step even when the last point is not a visit. -/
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
    {x y : Int}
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


open GSH.Incidence GSH.Beacon
variable {Aux : Type}
    {F₀ : Almanac T R s C L (Record D M V b Aux)}
    {t₀ t₁ t₂ : Incidence.Program A M V D b Aux g.d}
    {o₀ o₁ : Run A → Prior → Record D M V b Aux}
    {l l' d₀ : Nat} {G : Board K H Y g.d}
    {a₁ a₂ : PortRef A M V D b Aux g.d}
    {w₀ : Journal A M (Record D M V b Aux) g.d}
    {table₀ : Record D M V b Aux → Intervals.Table s S}


structure ThroughPoint (F : Almanac T R s C L Y) (t u : Tape A M Y g.d)
    (q : Nat) : Prop where
  old : WellFormed L t
  new : WellFormed L u
  copy : ∃ n, SamePast t u n ∧ (F.line t).Exposed (F.line u) n ∧
    (F.line t).site n ∧ (F.line t).clock s.δ q+100*s.δ<(F.line t).clock s.δ n

namespace ThroughPoint
variable (e : ThroughPoint F t u q)
include e

omit e in
theorem of_inward (ha : WellFormed L t) (hb : WellFormed L u)
    (past : Inward F t u i k)
    (limit : (F.line t).clock s.δ q+100*s.δ≤(F.line t).clock s.δ i+k*s.δ) :
    ThroughPoint F t u q := by
  obtain ⟨n,copy,_,a,b,c,_,span⟩ := past
  exact ⟨ha,hb,n,copy,Timeline.exposed (A:=F.actual t ha) (B:=F.actual u hb)
    (P:=F.P) (o:=F.o t) (o':=F.o u) copy a b rfl rfl c,c,Nat.lt_of_le_of_lt limit span⟩

theorem past : SamePast t u (q+1) := by
  obtain ⟨n,copy,_,_,span⟩ := e.copy
  apply copy.shorter
  apply Nat.lt_of_not_ge
  intro no
  have := (F.line t).ordered s.δ no
  omega

theorem cost (early : i≤q) : (F.line t).clock s.δ i=(F.line u).clock s.δ i := by
  obtain ⟨n,_,cmp,site,span⟩ := e.copy
  apply cmp.clock site
  apply Nat.le_of_not_gt
  intro no
  have := (F.line t).ordered s.δ (Nat.le_trans (Nat.le_of_lt no) early)
  omega

theorem alive (early : i≤q) (yes : Alive (F.line u) i) :
    Alive (F.line t) i ∧ F.Common S t u i ∨
    Alive (F.line t) i ∧ ¬F.highOK S u i ∧ ¬F.highOK S t i := by
  obtain ⟨n,copy,cmp,_,span⟩ := e.copy
  have le : i≤n := by
    apply Nat.le_of_not_gt
    intro no
    have := (F.line t).ordered s.δ (Nat.le_trans (Nat.le_of_lt no) early)
    omega
  have live : Alive (F.line t) i := ⟨Nat.lt_of_le_of_lt le cmp.live,
    (cmp.same _ le).trans yes.2⟩
  have lo : (F.line t).next i<n := by
    apply Nat.lt_of_not_ge
    intro no
    have := (F.measured t e.old).cost_high live.1
    have := (F.line t).ordered s.δ no
    have := (F.line t).ordered s.δ early
    omega
  by_cases width : i+S.widthAt≤(F.line t).next i
  · exact .inl ⟨live,⟨e.old,live,width,Nat.lt_trans lo cmp.live,rfl⟩,e.new,
      copy.shorter (Nat.le_of_lt lo),Nat.lt_trans lo cmp.other⟩
  have same := (cmp.next (i:=i) (Or.inl rfl)).eq (Nat.le_of_lt lo)
  exact .inr ⟨live,fun h => width (by rw [same];exact h.2.2.1),fun h => width h.2.2.1⟩

theorem steady (prompt : F.Prompt S G)
    (early : i≤q) (yes : Alive (F.line u) i) :
    Alive (F.line t) i ∧ F.steady S G t i=F.steady S G u i := by
  rcases e.alive (S:=S) early yes with ⟨live,ready⟩|⟨live,x,y⟩
  · exact ⟨live,ready.same_steady prompt⟩
  exact ⟨live,by simp only [Almanac.steady,Almanac.highData,x,y,ite_false]⟩

end ThroughPoint
end
end GSH.Follow
