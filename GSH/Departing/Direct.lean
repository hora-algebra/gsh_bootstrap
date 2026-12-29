module

public import GSH.Departing.Candidate

@[expose] public section

/-! At a terminal the command contains the pair of physical
messages. The location used to find its first site remains within
the allocated clearance of the cut. -/
set_option autoImplicit false
namespace GSH.Departing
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


variable {G : Board K H Y g.d} {φ : H → H} {goal : Call p M V}

open Assimilation
variable {veto : Int → Prop} {key key' : P.J}
variable {mc mc' : Int}


open Rejoin Terminal.Circuit Wiring CountClock
variable {ℓ₀ ℓ₁ tail₀ tail₁ pad₀ pad₁ m₀ m₁ : Int} {v₀ v₁ v₂ : N.Arm} {a₂ a₃ a₄ : H}

open Necklaces
variable {G₀ : Run A} {later₀ : Int} {θ : Nat}

variable {σ : Pitch π} {ω : Int}



structure Directed (F : Almanac T R s C L Y) (S : Station K P) (G : Board K H Y g.d)
    (t : Tape A M Y g.d) (i j slack : Nat) (goal : Call p M V) : Prop where
  active : F.highOK S t i
  paid : ∃ tag, Station.payment (T:=T) goal tag (total F t i) (F.steady S G t i)
  lo : j≤F.whereAt S G t i+slack
  hi : F.whereAt S G t i≤j+slack

namespace View
variable (h : View F B C₁ t i j ρ r q f c h₀ β e α ℓ₀ a₂ v₀)
include h

theorem terminal (size : Stage F B W)
    (a : Contrast F B t j r h₁)
    (yes : (reply F B t i r c).later=true)
    (seen : Circuit.Receiver S (F.grid t) j h₁ y)
    (on : ρ.q≤γ.Q → (reply F B t i r c).extra=true) :
    ∃ x, (B.Far (reply F B t i r c) (F.zeta t i) h₀ (S.east h₁) x ∨
      B.NearHit (reply F B t i r c) (F.zeta t i) h₀ (S.east h₁) x) ∧
      j≤r+x ∧ r+x≤j+(S.F.N+B.reach) := by
  by_cases w : γ.Q<ρ.q
  · exact ⟨_,.inl (h.far size yes a w seen),by omega,by have := size.reach;have := S.F.toFrame.positive;omega⟩
  have k := h.actual size yes
  have tiny : Short γ.Q (reply F B t i r c).q (reply F B t i r c).phase :=
    ⟨by rw [k.time.1,k.epoch];exact Orbit.primitive k.cycle _,by rw [k.time.1];omega⟩
  have v := h.small size yes (h.shallow size a) (on (by omega)) tiny seen (h.foreign size a tiny)
  refine ⟨_,.inr v,?_⟩
  unfold error
  have := h.inlet.nominal.1;have := h.inlet.nominal.2
  have := h.inlet.actual.cut;have := (size.digit t i).2
  have := size.lag;have := size.interval;have := size.scale
  omega

theorem emits (size : Stage F B W) (a : Contrast F B t j r h₁)
    (yes : (reply F B t i r c).later=true)
    (seen : Circuit.Receiver S (F.grid t) j h₁ y)
    (on : ρ.q≤γ.Q → (reply F B t i r c).extra=true)
    (env : Script B t table W o w) (free : ((desk F B table ν).calls t i).mark=none)
    (west : PowerTrials.West (S.X.atKey key) S.B h₀ β (j-i:Int) mc
      (cut (fromGap R.letter t i) 0 (j-i:Int))) :
    Directed F S (desk F B table ν) t i j (S.F.N+B.reach).toNat (pair (S.west h₀) (S.east h₁)) := by
  obtain ⟨x,arrive,lo,hi⟩ := h.terminal size a yes seen on
  obtain ⟨v,eq,pay⟩ := (h.actual size yes).emits (send B.early c.seed)
    (h.silent size yes (h.shallow size a)) west arrive
  have gave : Station.payment (T:=T) (pair (S.west h₀) (S.east h₁)) (some (send B.early c.seed v))
      (total F t i) (F.steady S (desk F B table ν) t i) := by
    rw [issued h.available,h.found.start env free]
    exact pay _ _
  have path := pointAt h.available gave.2.1
  rw [h.found.leave,eq] at path
  have := h.forward size;have := size.step;have := B.size
  exact ⟨h.available,⟨_,gave⟩,by omega,by omega⟩

theorem directs (size : Stage F B W) (short : L≤80*g.base)
    (limit : γ.Q≤W.Q₀)
    (a : Contrast F B t j r h₁) (seen : Circuit.Receiver S (F.grid t) j h₁ y)
    (high : HighOrigin P₀ w o (F.actual t ha) n a' b n₂ i)
    (endAt : W.coord w b=j)
    (env : Script B t table W o w) (free : ((desk F B table ν).calls t i).mark=none)
    (west : PowerTrials.West (S.X.atKey key) S.B h₀ β (j-i:Int) mc
      (cut (fromGap R.letter t i) 0 (j-i:Int))) :
    Directed F S (desk F B table ν) t i j (S.F.N+B.reach).toNat (pair (S.west h₀) (S.east h₁)) := by
  have yes := h.late size (h.shallow size a) high endAt
  exact h.emits size a yes seen
    (fun _ => h.extra size (by have := h.exact;omega) short env.text) env free west

end View

end
end GSH.Departing
