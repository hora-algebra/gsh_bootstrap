module

public import GSH.Mixed.Geom.EastTrail

@[expose] public section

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
variable {u' : Tape A M Y g.d} {log : Journal A M Y g.d}

variable {t₃ t₄ : Incidence.Program A M V D b Aux g.d} {u₂ u₃ : Tape A M Y g.d}
    {fore aft i₂ q₂ m : Nat}

open GSH.Bidding
open Mixed.Cold.PortPack
variable {E₁ : Ledger F₀}


namespace EastTrail
variable (h : EastTrail F₀ t₀ t₁ t₂ t₃ t₄ i' j j' n m k)
include h


theorem inner {u v : Nat} (pos : u+m=v+n) (late : n≤u)
    (close : (F₀.line t₄).clock s.δ v≤(F₀.line t₄).clock s.δ m+radius k*s.δ+100*s.δ) :
    ThroughPoint F₀ t₂ t₃ u ∧
    (F₀.line t₂).clock s.δ u≤(F₀.line t₂).clock s.δ j+radius k*s.δ+146*s.δ := by
  have rate := h.change.discrepancy pos late
  have := h.cost
  have := stretch k s.δ
  have tp := h.cut.bridge h.shared.ha h.change.old (q:=u) (by omega)
  refine ⟨tp,?_⟩
  rw [tp.cost (Nat.le_refl _)]
  omega

theorem outer {u v : Nat} (pos : u+j'=v+j) (late : j'≤v)
    (close : (F₀.line t₂).clock s.δ u≤(F₀.line t₂).clock s.δ j+radius k*s.δ+146*s.δ) :
    ThroughPoint F₀ t₀ t₁ v ∧
    (F₀.line t₀).clock s.δ v≤(F₀.line t₀).clock s.δ i'+scope k*s.δ := by
  have rate := h.shared.symm.discrepancy pos.symm late
  have := h.donor_fee
  have := stretch k s.δ
  have tp := h.donor.bridge h.old h.shared.hb (q:=v) (by omega)
  refine ⟨tp,?_⟩
  rw [tp.cost (Nat.le_refl _)]
  omega

theorem site_fee {v : Nat} (late : j'≤v)
    (close : (F₀.line t₀).clock s.δ v≤(F₀.line t₀).clock s.δ i'+scope k*s.δ) :
    Beacon.distance ((F₀.line t₀).clock s.δ i') ((F₀.line t₀).clock s.δ v) (scope k*s.δ) :=
  ⟨Nat.le_trans ((F₀.line t₀).ordered _ (Nat.le_trans h.entry late)) (Nat.le_add_right ..),close⟩

theorem marks_fee {v : Nat} (late : j'≤v)
    (close : (F₀.line t₀).clock s.δ v≤(F₀.line t₀).clock s.δ i'+scope k*s.δ) :
    Beacon.distance ((F₀.line t₀).clock s.δ i') (bill F₀ t₀ v) (scope k*s.δ) := by
  have := (F₀.line t₀).ordered s.δ (Nat.le_trans h.entry late)
  have := (F₀.line t₀).at_most s.δ (Nat.sub_le v (100*s.δ))
  have := (F₀.line t₀).ordered s.δ (Nat.sub_le v (100*s.δ))
  have := stretch k s.δ
  unfold Beacon.distance Bidding.bill
  omega

end EastTrail
end
end GSH.Follow
