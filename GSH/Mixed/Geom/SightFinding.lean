module

public import GSH.Mixed.Geom.VisibleSight

@[expose] public section

/-! The actual relation selected by the finite desk is exactly
the signed look relation at this angular origin. -/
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

theorem Fits.positionAt (fit : Fits F B) :
    (i:Int)+F.zeta t i+B.reach=((i+probe F B t i:Nat):Int) := by
  rw [Int.natCast_add,scalar]
  exact (fit.position _ _).symm

theorem Finding.look (hit : Finding F B t i r q f c) :
    B.look (line R.letter (letters t)) (plainAt T R t) i (F.zeta t i) hit.tone f r := by
  unfold Circuit.look
  rw [hit.fits.positionAt]
  have h := hit.hit.long
  change _+(5*B.Ys).toNat≤_ at h
  exact emits hit.hit.run rfl (by omega)

theorem of_look (e : B.look (line R.letter (letters t)) (plainAt T R t)
    i (F.zeta t i) ρ f x) (fit : Fits F B) (high : F.highOK S t i) :
    ∃ (c : Sample A M Y s g)
      (a₁ : Finding F B t i x.toNat ρ.q.toNat f c), x=(x.toNat:Int) ∧ a₁.tone=ρ := by
  unfold Circuit.look at e
  rw [fit.positionAt] at e
  have := e.long
  have := B.size
  have := B.wide
  have := ρ.size
  have := ρ.pos
  have := fit.scale
  have nonneg : 0≤x := by omega
  have sight := e
  rw [←Int.toNat_of_nonneg nonneg] at sight
  have test : Detect F B t i x.toNat ρ.q.toNat f :=
    ⟨by change _+(5*B.Ys).toNat≤_;omega,reading sight (by omega) (by omega) (by omega)⟩
  obtain ⟨c,a₁⟩ := finding high fit test
  exact ⟨c,a₁,by omega,by cases ρ;unfold Finding.tone;congr;dsimp;omega⟩

theorem sees (fit : Fits F B) (high : F.highOK S t i) (no : tracks F B t i=none) :
    ¬B.look (line R.letter (letters t)) (plainAt T R t) i (F.zeta t i) ρ f x := by
  intro hit
  obtain ⟨_,e,_⟩ := of_look hit fit high
  rw [e.chosen] at no
  cases no

end
end GSH.Startup
