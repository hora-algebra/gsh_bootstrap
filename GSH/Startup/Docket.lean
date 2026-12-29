module

public import GSH.Startup.Finding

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

namespace Finding
variable (a₁ : Finding F B t i r q f c)
include a₁

theorem pitch_le : (q:Int)≤π.d := by
  rw [a₁.fits.scale]
  exact Int.ofNat_le.mpr a₁.hit.run.run.small

def tone (a₁ : Finding F B t i r q f c) : CountClock.Pitch π :=
  ⟨q,a₁.hit.run.run.least.1,a₁.pitch_le⟩

theorem entry : c.file.entry=index F B t i r q := by rw [a₁.file];rfl

theorem residue :
    (datum F B t i c).span%B.early.horizon=span F t i r%B.early.horizon := by
  change ((c.file.residue-(F.zeta t i:Int))%B.early.horizon)%B.early.horizon=_
  rw [Int.emod_emod,a₁.file]
  change (((r-i:Nat):Int)%B.early.horizon-(F.zeta t i:Int))%B.early.horizon=_
  have e : i≤r := by have := a₁.hit.long;omega
  rw [Int.sub_emod,Int.emod_emod,←Int.sub_emod,span,←scalar]
  congr 1
  omega

theorem accuracy (multiple : N.s.period∣(g.period:Int))
    (saved : Intervals.Saved B R o table)
    (text : t=W.project w T o) :
    B.Accuracy (datum F B t i c) a₁.tone (span F t i r) (ask F table t i c) := by
  have good (yes : c.file.entry.isSome=true) :
      ask F table t i c=B.record a₁.tone (span F t i r) := by
    rw [ask,a₁.entry]
    rw [a₁.entry] at yes
    exact Intervals.answered multiple saved text (a₁.fits.early t i)
      (Option.isSome_iff_ne_none.mp yes) rfl
  refine ⟨?_,a₁.residue,fun h => congrArg Prod.fst (good h),?_⟩
  · exact congrArg Nat.cast a₁.pitch
  · intro h _ _
    exact congrArg Prod.snd (good (Bool.and_eq_true_iff.mp h).1)

theorem calls (multiple : N.s.period∣(g.period:Int))
    (saved : Intervals.Saved B R o table)
    (text : t=W.project w T o) :
    (desk F B table ν).calls t i=B.calls (send B.early c.seed)
      (focus B.early ν (scan F B.early t i)) (F.zeta t i) (some (reply F B t i r c)) := by
  change choose B.early table ν (scan F B.early t i)=_
  have eq := a₁.chosen
  unfold tracks probe at eq
  rw [choose]
  simp only [zero a₁.atSite a₁.fits.δ,eq]
  exact (a₁.accuracy multiple saved text).calls _ _ (a₁.fits.digit _ _)

theorem leave (v : Terminal.TPoint B.Ys) :
    (desk F B table ν).path t i (send B.early c.seed v)=max i (r+Terminal.relative v:Int).toNat := by
  have dep := a₁.hit.run.departure (i:=i) (b:=probe F B t i) rfl
  exact Survey.path_far (Reading F) (policy g B.early table ν B.horizon_pos)
    dep (u:=c.seed) (z:=send B.early c.seed v) rfl a₁.fromSite.symm a₁.pitch.symm

end Finding

theorem no_detection (ok : F.highOK S t i) (fit : Fits F B) (no : tracks F B t i=none) :
    (desk F B table ν).calls t i=
      ⟨focus B.early ν (scan F B.early t i),none,none⟩ := by
  change choose B.early table ν (scan F B.early t i)=_
  unfold tracks probe at no
  rw [choose]
  simp only [zero ok fit.δ,no]

end
end GSH.Startup
