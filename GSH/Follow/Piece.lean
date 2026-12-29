module

public import GSH.Follow.Steps

@[expose] public section

/-! Exact translation of a frame test at a live site. Its
nominal left endpoint is invariant by construction. At a
binding upper limit for the actual input, the input trim
itself can be compared by looking at the preceding frame. -/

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

namespace Continued
variable (h : Continued F t u j j')
include h

theorem source (delay : s.δ+200*s.R≤n) (ok : F.highOK S t (j+n)) {z : Y × Int}
    (found : Intervals.value L (Intervals.zone s) b q t (j+n) (j+r)=some z) :
    Intervals.value L (Intervals.zone s) b q u (j'+n) (j'+r)=some z := by
  obtain ⟨W,w,w',a,a',o,o',p,rfl,rfl⟩ := h.pair
  obtain ⟨z,x⟩ := z
  obtain ⟨U,l,period,lower,upper,t₀,t₁,len,rfl,rfl⟩ := Intervals.actual (F:=F) p.left.text found
  have k := strict h.ha l ok.2.1.2 ok.2.1.1 (a:=a) (by omega) (by omega)
  obtain ⟨Z,m,eq⟩ := p.panels l k
  have bdx : Z.start≤W.coord w' a'+n+b+10*g.d := by
    by_cases reach : W.coord w' a'+n≤Z.start
    · have ok' := (h.ok delay S).mp ok
      have := start_bound h.hb m l p.symm eq.symm ok'.2.1.2 ok'.2.1.1 (by omega) reach
      omega
    omega
  have sy := eq.stop
  have tag : Z.frame.q.val=q := by
    rw [Panel.frame,Z.ok.frame_q,←eq.firm.period,←U.ok.frame_q]
    exact period
  have bdy : W.coord w' a'+n≤Z.start+Intervals.zone s := by
    have ok' := (h.ok delay S).mp ok
    have first := (F.actual u h.hb).ruler.close (W.coord w' a'+n)
    have := F.space.facts;have := F.space.align
    have e : (F.actual u h.hb).ruler.scalar (W.coord w' a'+n)<W.coord w' a'+n+s.g :=
      (F.P.range _ _ _).2
    have nearEnd : (F.actual u h.hb).ruler.scalar (W.coord w' a'+n) ≤ Z.stop+10*g.d := by
      omega
    have start : ((F.actual u h.hb).ruler.scalar (W.coord w' a'+n) : Int) ≤
        Z.nominalStart+2*s.δ :=
      Panel.start_bound (A:=F.actual u h.hb) (B:=Z) ok'.2.1.2 ok'.2.1.1 nearEnd
    have := Z.geometry
    unfold Intervals.zone
    omega
  refine Eq.trans (Intervals.interval (F:=F) (U:=Z) h.short tag bdy bdx (by omega)
    (by omega) (by omega)) ?_
  have := eq.left;have := eq.right
  exact congrArg some (Prod.ext eq.data.symm (by dsimp;omega))

end Continued
end
end GSH.Follow
