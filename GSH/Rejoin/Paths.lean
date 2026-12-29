module

public import GSH.Rejoin.Origin

@[expose] public section

/-! A change of names on the two sides of a splice acts on actual
letters by the same translation as the seam. -/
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


variable {G : Board K H Y g.d}

theorem data (ok : F.highOK S t i) (G : Board K H Y g.d) :
    F.highData S G t i=some (F.steady S G t i) := by
  simp only [Almanac.highData,ok,ite_true,Almanac.steady,Option.getD_some]

theorem pointAt (ok : F.highOK S t i) {a : H} (h : (F.steady S G t i).start=some a) :
    F.whereAt S G t i=G.path t i a := by
  unfold Almanac.whereAt
  rw [data ok,Option.bind_some,h]

theorem defaultAt (ok : F.highOK S t i) (h : (F.steady S G t i).start=none) :
    F.whereAt S G t i=(F.chart t).scalar i := by
  unfold Almanac.whereAt
  rw [data ok,Option.bind_some,h]

def Starts (F : Almanac T R s C L Y) (S : Station K P) (G : Board K H Y g.d)
    (t u : Tape A M Y g.d) (i i' j j' : Nat) :=
  ((F.steady S G t i).start=none ∧ (F.steady S G u i').start=none) ∨
  j≤F.whereAt S G t i ∧ F.whereAt S G t i+j'=F.whereAt S G u i'+j

namespace Joint
variable (h : Joint F B t u i i' j j' q r r' f f' c c' h₀ β β' y e e')
include h

theorem paths (size : Stage F B W) (st : i≤j) (st' : i'≤j')
    (env : Script B u table W o' w')
    (free : ((desk F B table ν).calls u i').mark=none)
    (near : e'=0 ∨ γ.Q<q ∨ (j':Int)+300*B.Ys≤r')
    (rr : (Pointed F B table ν u i').bind (some ∘ name B.early c.seed)=
      Pointed F B table ν t i) :
    Starts F S (desk F B table ν) t u i i' j j' := by
  cases a : Pointed F B table ν u i' with
  | none =>
    rw [a] at rr
    exact .inl ⟨rr.symm,a⟩
  | some p₀ =>
    obtain ⟨v,rfl,t₀,out,k⟩ := origin h.second env free a
    have b : Pointed F B table ν t i=some (send B.early c.seed v) := by
      rw [←rr,a];rfl
    have endEq := h.last
    have late := h.late
    have first := earlyCut h.second size h.new (by omega) near k
    right
    rw [pointAt h.first.atSite b,pointAt h.second.atSite a]
    erw [h.first.leave,h.second.leave]
    omega

end Joint

end
end GSH.Rejoin
