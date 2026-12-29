module

public import GSH.Mixed.Geom.Backup

@[expose] public section

/-! One ordinary loss suffices either to request a long
placement, or to supply every near placement on the short
necklace. A displaced long arm is handled in the next stage. -/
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
variable {window origin : Nat} {proof : WellFormed L t} {G : Run A}
    {later₀ : Int} {P₀ : Pins W}


def LongChoice (B : Circuit γ C₀ N) (ρ : CountClock.Pitch π) (n : Nat) :=
  30*N.s.C≤n ∧ N.s.theta n<1000 ∧ (ρ.q≤γ.Q → ¬N.backup n) ∧ 0<B.Ys

theorem Recovery.split (h : Recovery F B W w t origin i x y ρ f r c G)
    (seat : Seated W F B) :
    (y≤x+P.pad ∧ LongChoice B ρ (G.count R)) ∨
      (ρ.q≤γ.Q ∧ NearChoice B x ρ r (G.count R)) := by
  by_cases ne : ρ.q≤γ.Q ∧ NearChoice B x ρ r (G.count R)
  · exact .inr ne
  have ok (small : ρ.q≤γ.Q) : ¬NearChoice B x ρ r (G.count R) :=
    fun e => ne ⟨small,e⟩
  have edge : (G.count R:Int)≥30*N.s.C ∧ y≤x+P.pad := by
    rcases h.cases with k|k|k
    · exact ⟨(seat.all_high h.small k.2).1,k.1⟩
    · have := P.pp
      exact ⟨Int.le_of_not_gt (fun e => ok k.2.1 (.inl e)),by omega⟩
    · exact (ok k.2.1 (.inr (.inr k.2.2.2))).elim
  have z := h.small
  rw [seat.top] at z
  exact .inl ⟨edge.2,edge.1,by omega,fun small b => ok small (.inr (.inl b)),
    B.size.2.2.2⟩

open Incidence
variable {Aux : Type}
  {F₀ : Almanac T R s C L (Record D M V b Aux)}
  {t₀ : Program A M V D b Aux g.d} {o₀ : Run A → Prior → Record D M V b Aux}
  {p₀ : WellFormed L t₀} {span₀ : Nat → Prop}
  {c₁ : Sample A M (Record D M V b Aux) s g}

theorem Recovery.present (h : Recovery F₀ B W w t₀ origin i x y ρ f r c₁ G)
    (seat : Seated W F₀ B)
    (lane : InLane (F₀.actual t₀ p₀) W w o₀ window origin i)
    (short : x≤i+100*(s.R:Int)) (first : y≤e)
    (near : i+(seamMargin W:Int)≤e)
    (next : e≤i+100*(s.R:Int)) (last : e+2*(g.d:Int)≤r)
    (small : ρ.q≤γ.Q) (choice : NearChoice B x ρ r (G.count R))
    (inside : span₀ e.toNat) :
    Bidding.presentAt F₀ seat.pins w o₀ t₀ i origin
      (Bidding.unresolved W w o₀ T t₀ (fun v => v.hi<origin)
        (fun v => origin<v.lo ∧ v≠G)) span₀ e := by
  have := h.onset
  apply Bidding.present_extra lane h.trace near last inside (κ:=0) _
    (h.quiet seat lane short first next last choice) next (by omega)
  rw [seat.lamp]
  intro big
  have := ρ.pos
  omega

end
end GSH.Startup
