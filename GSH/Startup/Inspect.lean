module

public import GSH.Startup.Sweep

@[expose] public section

set_option autoImplicit false
namespace GSH.Startup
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
open GSH.Survey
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
  {β x₁ x₂ : Int} {h : High.Line A} {family : High.Family K.n}


theorem criterion (shape : S.Shape (Periods.localLine R t i) β family) :
    Periods.test S (Periods.localLine R t i) (shift f i) ↔
      Circuit.Inner S family (line R.letter (letters t)) f i := by
  rw [Periods.criterion shape]
  unfold Circuit.Inner Circuit.gate
  constructor
  · intro a d j lo hi
    have same := a d (j-i) (by omega) (by unfold Periods.cutoff;omega)
    change line R.letter (letters t) (i+(j-i:Int))=f (i+(j-i:Int)) at same
    rwa [show (i:Int)+(j-i)=j by omega] at same
  intro a d j lo hi
  unfold Periods.cutoff at hi
  exact a d (i+j) (by omega) (by omega)

theorem inactive (ok : F.highOK S t i) (fit : Fits F B) (none₀ : tracks F B t i=none)
    (clean : ((desk F B table ν).calls t i).mark=none) (h : High.Line A) :
    S.Pass ((desk F B table ν).calls t i) h (F.zeta t i) := by
  rw [no_detection ok fit none₀] at clean ⊢
  exact ⟨clean,by simp [Station.quiet],by simp [Station.quiet]⟩

structure Script (B : Circuit γ C₀ N) (t : Tape A M Y g.d)
    (table : Y → Intervals.Table s S) (W : Control R) (o : Run A → Prior → Y) (w : Word A) :
    Prop where
  multiple : N.s.period∣(g.period:Int)
  saved : Intervals.Saved B R o table
  text : t=W.project w T o

namespace Finding
variable (a₁ : Finding F B t i r q f c)
include a₁

theorem internal (shape : S.Shape (Periods.localLine R t i) β family)
    (yes : (reply F B t i r c).extra=true) :
    Circuit.Inner S family (line R.letter (letters t)) f i :=
  (criterion shape).mp (a₁.gate.mp yes).2.2

theorem start (env : Script B t table W o w)
    (clean : ((desk F B table ν).calls t i).mark=none) :
    (desk F B table ν).calls t i=B.calls (send B.early c.seed)
      none (F.zeta t i) (some (reply F B t i r c)) := by
  have eq := a₁.calls (ν:=ν) env.multiple env.saved env.text
  rw [desk_mark] at clean
  rw [eq,clean]

theorem checked (env : Script B t table W o w)
    (clean : ((desk F B table ν).calls t i).mark=none)
    (size : Range F B) (move : Spins F B t i e)
    (inner : a₁.tone.q≤γ.Q → (reply F B t i r c).extra=true → (S.F.info h₀).1≠.outer)
    (src : B.Sending C₁ a₁.tone f i r x β e h₀ opt)
    (dest : Circuit.Receiver S (F.grid t) x h₁ y)
    (active : B.Arriving C₁ (line R.letter (letters t)) (plainAt T R t) (F.grid t)
      x y h₁ opt)
    (differ : h₀≠h₁) (h : High.Line A) :
    S.Pass ((desk F B table ν).calls t i) h (F.zeta t i) := by
  rw [a₁.start env clean]
  have ok := B.checked size.sizes src (a₁.inquiry inner) (a₁.sweep size move) dest active
  exact ok.open_lane C₁ _ differ _

end Finding

end
end GSH.Startup
