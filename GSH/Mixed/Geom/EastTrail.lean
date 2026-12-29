module

public import GSH.Mixed.Geom.WallThrough
public import GSH.Mixed.Geom.ShiftedStep

@[expose] public section

/-! Three views at the eastern end of a U transaction. The original
and renewed high witness are t₀,t₁. On the receiving side t₂ is the
literal projection, t₃ is its prefix through the first seal after
the actual U and t₄ is that episode after a permitted change of
history. The two physical cuts are j and j', and the two U outputs
are n and m. -/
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


structure EastTrail (F : Almanac T R s C L (Record D M V b Aux))
    (t₀ t₁ t₂ t₃ t₄ : Incidence.Program A M V D b Aux g.d)
    (i' j j' n m k : Nat) : Prop where
  old : WellFormed L t₀
  donor : Inward F t₀ t₁ i' (scope k)
  entry : i'≤j'
  fee : (F.line t₀).clock s.δ j'≤(F.line t₀).clock s.δ i'+245*s.δ
  shared : Boundary.Suffix F t₂ t₁ j j'
  short : L≤80*g.base
  laws : Laws T
  pair : ∃ (W : Control R), ∃ w w' a b o o',
    TwinSuffix T W w w' a b o o' t₂ t₁ ∧ W.coord w a=j ∧ W.coord w' b=j'
  low : ∀ a : PortRef A M V D b Aux g.d, a.Known L t₂ → n<a.output →
    ∃ a', SeenAs L t₂ t₁ ((j':Int)-j) a a' ∧ j'<a'.output
  near : j≤n+3*g.d
  price : (F.line t₂).clock s.δ n≤(F.line t₂).clock s.δ j+44*s.δ
  cut : Inward F t₂ t₃ j (scope k)
  change : Late F t₃ t₄ n m


namespace EastTrail
variable (h : EastTrail F₀ t₀ t₁ t₂ t₃ t₄ i' j j' n m k)
include h


theorem ready (e : t₄=Journal.erase w₀) : Almanac.permitted L w₀ :=
  show WellFormed L (Journal.erase w₀) by rw [←e];exact h.change.new

theorem donor_fee :
    (F₀.line t₁).clock s.δ j'≤(F₀.line t₀).clock s.δ i'+245*s.δ := by
  have span := stretch k s.δ
  have tp := ThroughPoint.of_inward h.old h.shared.hb h.donor
    (q:=j') (by have := h.fee;omega)
  rw [←tp.cost (Nat.le_refl _)]
  exact h.fee

theorem cost :
    (F₀.line t₃).clock s.δ n≤(F₀.line t₂).clock s.δ j+44*s.δ := by
  have span := stretch k s.δ
  have tp := ThroughPoint.of_inward h.shared.ha h.change.old h.cut
    (q:=n) (by have := h.price;omega)
  rw [←tp.cost (Nat.le_refl _)]
  exact h.price

end EastTrail
end
end GSH.Follow
