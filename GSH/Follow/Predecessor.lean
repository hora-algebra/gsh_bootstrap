module

public import GSH.Follow.Strict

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

theorem predecessor (act : U.Actual o) (lt : U.run.start R<U.prior.out) :
    ∃ Z : Panel W w T t, Z.Actual o ∧ Z.run.Before U.run ∧ Z.date=U.prior.out ∧
        U.start≤Z.stop+3*g.d := by
  obtain ⟨l,r,pos⟩ := act
  rcases List.eq_nil_or_concat l with rfl|⟨l',G,e⟩
  · rw [pos.fromPrior] at lt
    exact (Nat.not_lt_zero _ lt).elim
  rw [List.concat_eq_append] at e
  subst l
  have p := pos.split
  rw [List.append_assoc,List.singleton_append] at p
  obtain ⟨Z,atZ,eq⟩ := Panel.at_list pos.project p
  have date : Z.date=U.prior.out := by
    rw [pos.fromPrior,Control.next_append,Panel.date,eq,atZ.fromPrior]
    rfl
  have order := pos.earlier G (by simp)
  have shape : Z.run.Before U.run := by rwa [eq]
  refine ⟨_,⟨_,_,atZ⟩,shape,date,?_⟩
  have := pos.coords.1
  have := atZ.coords.2.2
  have small : U.first≤U.run.start R+3*g.d := U.ok.port_trims.2.1
  have first : U.prior.out≤U.first := U.ok.early.1
  have := W.coord_mono w (i:=Z.date) (j:=U.first) (by omega)
  omega

theorem earlier (act : U.Actual o) (prior : Z₀.Actual o)
    (order : Z₀.run.Before U.run) : Z₀.date≤U.prior.out := by
  obtain ⟨_,_,pos⟩ := act
  rw [pos.fromPrior]
  exact prior.date_le pos.split ((Control.earlier_iff pos.split).mpr ⟨Z₀.ok.run,order⟩)

end
end GSH.Follow
