module

public import GSH.Mixed.Geom.LinkReads
public import GSH.Mixed.Geom.PairedClose
public import GSH.Mixed.Geom.PairedRoad
public import GSH.Mixed.Geom.ChapterPair
public import GSH.Mixed.Geom.PairedCuts
public import GSH.Mixed.Geom.PairedMatch

@[expose] public section

set_option autoImplicit false
namespace GSH.Relocation
open Mixed Mixed.Cold Mixed.Geom Mixed.Geom.Tape Mixed.PacketSpec Avoider Recall
open scoped Classical
noncomputable section
variable {A M V Y H E : Type} {T : Action A M V} {p : Param}
    {s : GSH.Sites.Scale} {g : RawScale} {R : Raw A g} {C : Code A M}
    {m L i j q r k z n : Nat} {F : Almanac T R s C L Y}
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



variable {v v' : Tape A M Y g.d}
    {x₀ x₁ n₀ m₀ n₁' m₁ n₃ m₃ p₃ a₃ k₃ j₃ q₃ j₄ fore aft fore' aft' : Nat}
    {G : Board K H Y g.d} 


theorem through_links (l : Retains F S G t v i i' n m)
    (r : Retains F S G u v' k k₃ n₀ m₀)
    (sl : j+m=j₃+n) (sr : j'+m₀=j₄+n₀)
    (result : Retains F S G t u i k j j') :
    Retains F S G v v' i' k₃ j₃ j₄ := by
  have := result.time;have := result.first
  have := l.time;have := l.first;have := r.time;have := r.first
  exact ⟨l.sum.symm.trans (result.sum.trans r.sum),
    l.signal.symm.trans (result.signal.trans r.signal),
    l.amount.symm.trans (result.amount.trans r.amount),by omega,by omega,
    l.both.symm.trans (result.both.trans r.both)⟩

/-- Vertical transfer of an episode with sufficient room for all the
nearby high visits. Only the charged distance to a physical seam matters. -/
structure NextLink (F : Almanac T R s C L Y) (t u : Tape A M Y g.d)
    (n m i q j j' k : Nat) : Prop where
  connects : ∃ v fore aft, Link F t v u n m i q fore aft ∧ 1002202≤fore ∧ 1002200≤aft
  adjust : j+m=j'+n
  awake : Alive (F.line u) q
  expense : Joining.Short F u j' k 447

namespace NextLink
variable (l : NextLink F t u n m i q j j' k)
include l

theorem old : WellFormed L t := by obtain ⟨_,_,_,d,_⟩ := l.connects;exact d.old
theorem new : WellFormed L u := by obtain ⟨_,_,_,d,_⟩ := l.connects;exact d.past.new
theorem eq : i+m=q+n := by obtain ⟨_,_,_,d,_⟩ := l.connects;exact d.pos
theorem early : n<i := by
  obtain ⟨_,_,_,d,lo,_⟩ := l.connects
  have := d.long (show 2≤_ by omega)
  have := F.space.facts
  omega

theorem retains (fit : Fits F B) (laws : Laws T) (table : Y → Intervals.Table s S) (ν : Int) :
    Retains F S (desk F B table ν) t u i q n m := by
  obtain ⟨_,_,_,d,lo,hi⟩ := l.connects
  exact d.here fit laws (by omega) (by omega) l.awake.2 table ν

theorem extendsAt (fit : Fits F B) (laws : Laws T)
    (late : q≤r) (live : (F.line u).site r)
    (near : (F.line u).clock s.δ r≤(F.line u).clock s.δ q+1000000*s.δ)
    (table : Y → Intervals.Table s S) (ν : Int) :
    ∃ x, i≤x ∧ x+m=r+n ∧ Retains F S (desk F B table ν) t u x r n m := by
  obtain ⟨_,_,_,d,lo,hi⟩ := l.connects
  exact d.keeps fit laws (by omega) (by omega) late live near table ν

theorem read (early : i≤j) (late : j'≤(F.line u).next q) (short : z≤k) :
    observed T R t (j+z)=observed T R u (j'+z) := by
  obtain ⟨_,_,_,d,lo,hi⟩ := l.connects
  exact d.reads (by omega) (by omega) early l.adjust l.awake.1 late l.expense short

end NextLink
end
end GSH.Relocation


