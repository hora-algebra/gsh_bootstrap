module

public import GSH.Mixed.Geom.EastRates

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


/-- A raw site is permitted to lie a little before the zone where
all high flags agree. Its whole translated marker window must fit.
The signed test on a settled column will use a later witness. -/
theorem marks (text : t₄=Journal.erase w₀)
    (late : m+s.δ+250*s.R<l)
    (yes : Alive (F₀.changed w₀) l)
    (fee : PortPack.close F₀ w₀ k m l) :
    ∃ d, j+d+m=l+n ∧ s.δ+200*s.R≤d ∧
      Alive (F₀.line t₃) (j+d) ∧ ThroughPoint F₀ t₂ t₃ (j+d) ∧
      ThroughPoint F₀ t₀ t₁ (j'+d) ∧
      (F₀.line t₀).clock s.δ (j'+d)≤(F₀.line t₀).clock s.δ i'+scope k*s.δ := by
  have live : Alive (F₀.line t₄) l := by rw [text];exact yes
  have high := fee.2
  unfold pay at high
  rw [←text] at high
  have lo : j+s.δ+200*s.R≤l-m+n := by
    have := F₀.space.facts
    have := F₀.space.room
    have := h.near
    omega
  obtain ⟨d,e⟩ := Nat.exists_eq_add_of_le (show j≤l-m+n by omega)
  have pos : j+d+m=l+n := by omega
  have seen : Alive (F₀.line t₃) (j+d) :=
    ⟨(h.change.live pos).mpr live.1,
      (h.change.suffix.meets pos (by omega)).trans live.2⟩
  obtain ⟨tp,rate⟩ := h.inner pos (by omega) (by omega)
  obtain ⟨outside,cost⟩ := h.outer (v:=j'+d) (by omega) (by omega) rate
  exact ⟨d,pos,by omega,seen,tp,outside,cost⟩

theorem alive (lk : ThroughPoint F₀ t₂ t₃ (j+d))
    (live : Alive (F₀.line t₃) (j+d))
    (late : s.δ+200*s.R≤d) :
    DaySite F₀ t₂ t₁ j j' d := by
  obtain ⟨x,_,a,_,cost⟩ := lk.copy
  have le : j+d≤x := by
    apply Nat.le_of_not_gt
    intro bad
    have := (F₀.line t₂).ordered s.δ (Nat.le_of_lt bad)
    omega
  exact ⟨h.shared,h.short,h.laws,h.pair,⟨Nat.lt_of_le_of_lt le a.live,
      (a.same _ le).trans live.2⟩,late⟩

theorem raw (text : t₄=Journal.erase w₀) (late : m+s.δ+250*s.R<l)
    (yes : Alive (F₀.changed w₀) l) (fee : PortPack.close F₀ w₀ k m l) :
    ∃ v, PortPack.raw F₀ t₀ k i' v ∧ (v:Int)+((j:Int)-j'+m-n)=l := by
  obtain ⟨d,pos,lo,live,tp,donor,cost⟩ := h.marks text late yes fee
  have there := (h.alive tp live lo).symm.here
  obtain ⟨x,_,a,_,price⟩ := donor.copy
  have le : j'+d≤x := by
    apply Nat.le_of_not_gt
    intro bad
    have := (F₀.line t₀).ordered s.δ (Nat.le_of_lt bad)
    omega
  exact ⟨j'+d,⟨⟨Nat.lt_of_le_of_lt le a.live,(a.same _ le).trans there.2⟩,
    h.site_fee (Nat.le_add_right ..) cost⟩,by omega⟩

end EastTrail
end
end GSH.Follow
