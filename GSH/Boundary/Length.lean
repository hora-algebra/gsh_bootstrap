module

public import GSH.Boundary.Counted
public import GSH.Mixed.Geom.SourceInterval
public import GSH.Mixed.Geom.Deep

@[expose] public section

/-! A literal observation at a high right cannot outlast the
unmodified strip. This also applies to a large least period
starting shortly *after* the physical cut. -/
set_option autoImplicit false
namespace GSH.Boundary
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

open Mix.Period High
variable {a b a' b' i' j' n₂ : Nat} {w w' : Word A}
    {W : Control R} {o o' : Run A → Prior → Y} {P₀ : Pins W}
    {A₀ : Timeline T R s C L Y} {x₀ : A}
open Mix.Tiles
variable {F' : Almanac T R s C L Y}
    {A₁ : Timeline T R s C L Y}
    {ha : WellFormed L t} {hb : WellFormed L u}
    {α β : Int} {p₁ p₂ c c' : Nat}

variable {U : Panel W w T t} {U' : Panel W w' T u}
    {aa bb nn n₁ i₁ : Nat}

variable {f : High.Line A}

theorem shorter (lit : LitSuffix T W w b o t)
    (clean : CleanRun T R t i r q f) (early : i≤W.coord w b+g.d) :
    r≤W.coord w (b+shelter g) := by
  have h := lit.light.1
  have align := h.fix (b+shelter g) (by omega) (Nat.le_refl _)
  have := allowances g
  have := W.margins
  have := g.positive
  apply Nat.le_of_not_gt
  intro long
  have tail := clean.sub (show i≤W.coord w b+g.d from early) (Nat.le_of_lt long)
  obtain ⟨x,z,lo,hi,left,right,span,e⟩ := h.raw lit.text tail (by omega) (Nat.le_refl _) (by omega)
  have := h.live
  have := h.fix x lo (by omega)
  obtain ⟨G,l,r,_,_,ok⟩ := Run.large_interval (L:=2*W.pre)
    (by omega) (by omega) tail.small (shifted_least tail.least _) e
  rcases Nat.lt_or_ge b G.lo with later|back
  · have := lit.bank.narrow ok later (by omega)
    omega
  have := lit.bank.stop _ ok back
  omega

theorem covered (lit : LitSuffix T W w b o t)
    (clean : CleanRun T R t i r q f)
    (lo : W.coord w b≤i) (early : i≤W.coord w b+g.d)
    (long : i+4*W.pre≤r) :
    ∃ U : Panel W w T t, U.Actual o ∧ U.Covers i r q f :=
  lit.light.1.enclose lit.text clean lo (shorter lit clean early) long

theorem extend (h : HighMeeting W w n a b n₂)
    (lit : LitSuffix T W w b o t) : HighMeeting W w n a b (b+shelter g) := by
  have east := lit.bank.cover.guard
  exact ⟨h.phase,h.left,h.right,h.placed,h.ordered,h.pads,
      by have := allowances g;unfold curb at this;omega,east.2.1,h.coverL,east.2.2⟩

end
end GSH.Boundary
