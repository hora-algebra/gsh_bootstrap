module

public import GSH.Rejoin.Declare

@[expose] public section

set_option autoImplicit false
namespace GSH.Rejoin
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

namespace Joint
variable (h : Joint F B t u i i' j j' q r r' f f' c c' h₀ β β' y 0 0)
include h

theorem ordinary (size : Stage F B W) (short : L≤80*g.base)
    (l : LitSuffix T W w b o t) (r₀ : LitSuffix T W w' b' o' u)
    (lo : W.coord w b=j) (hi : W.coord w' b'=j')
    (dest : Circuit.Receiver S (F.grid t) j h₀ y)
    (ban : B.restriction (line R.letter (letters t)) (plainAt T R t)
      (Circuit.threshold S) j)
    (big : B.promise h₀ (reply F B t i r c) (β+y) y)
    (send : TPoint B.Ys → ι) :
    B.calls send none (F.zeta t i) (some (reply F B t i r c))=
    B.calls send none (F.zeta u i') (some (reply F B u i' r' c')) := by
  apply h.fixed size (h.active size short l r₀ lo hi) _ big send
  intro _ _ _
  apply B.off (h.old.noNear size h.first dest ban)
  have p : 0<Circuit.threshold S := by
    have := S.width_bounds
    unfold Circuit.threshold
    omega
  exact h.new.noNear size h.second (receiver h.meet.toSuffix size.delay dest)
    (h.meet.toSuffix.restrict p ban)

theorem followers (same : line R.letter (letters t) j=line R.letter (letters u) j')
    (clean : (observed T R u j').2=none)
    (run : CleanRun T R t j r q f) :
    CleanRun T R u j' r' q f' := by
  have a₁ := h.second.hit.run.run
  refine ⟨a₁.least,a₁.small,?_⟩
  intro k start stop
  have p := h.last
  let z := k-j'+j
  have le : j≤z ∧ z<r ∧ z+j'=k+j := by unfold z;omega
  have eq := h.meet.toSuffix.all (x:=z) (x':=k) same (by omega) (by omega)
  have v := congrFun h.phase ((z:Int)-r)
  unfold shift at v
  rw [show (r:Int)+(z-r)=(z:Int) by omega,show (r':Int)+(z-r)=(k:Int) by omega] at v
  refine Prod.ext ((signal_label _ _ _ _).trans
    (eq.symm.trans ((run.label le.1 le.2.1).trans v))) ?_
  by_cases k₀ : k=j'
  · subst k;exact clean
  have w := h.meet.seen (k-j') (by omega)
  rw [show j+(k-j')=z by omega,show j'+(k-j')=k by omega] at w
  rw [←w,run.read _ le.1 le.2.1]

theorem backup (size : Stage F B W) (short : L≤80*g.base)
    (l : LitSuffix T W w b o t) (r₀ : LitSuffix T W w' b' o' u)
    (lo : W.coord w b=j) (hi : W.coord w' b'=j')
    (same : line R.letter (letters t) j=line R.letter (letters u) j')
    (clean : (observed T R u j').2=none)
    (run : CleanRun T R t j r q f)
    (real : B.Covered (line R.letter (letters t)) (F.grid t) h.first.tone f r j y h₀)
    (onset : Declares C₀ R t i j q f h₀)
    (peer : Declares C₀ R u i' j' q f' h₀)
    (send : TPoint B.Ys → ι) :
    B.calls send none (F.zeta t i) (some (reply F B t i r c))=
    B.calls send none (F.zeta u i') (some (reply F B u i' r' c')) := by
  have named := h.active size short l r₀ lo hi
  apply h.fixed size named
  · intro yes _ long
    have := h.late
    have := h.last
    have := B.size
    have v := named long
    have eq : (reply F B t i r c).extra=(reply F B u i' r' c').extra := by
      apply Bool.eq_iff_iff.mpr
      rw [onset.replies h.first run (by omega),
        peer.replies h.second (h.followers same clean run) (by omega),v.1,v.2]
    have k : B.Central (reply F B t i r c) (reply F B u i' r' c') h₀ β β' y := by
      refine ⟨h.openSeal size yes,h.old.left,h.new.left,h.right,
        congrArg (fun a => a%Terminal.order N) h.length,eq,h.delayed size yes,?_⟩
      intro s₀
      exact (real.chart h.first.shared s₀).2.1.native
    exact fun _ _ _ => k.iff_hit
  · intro large
    have a : (reply F B t i r c).q=h.first.tone.q := h.first.shared.count
    rw [a] at large
    exact (Int.not_lt_of_ge real.small.small large).elim

end Joint

end
end GSH.Rejoin
