module

public import GSH.Founding.Neutral

@[expose] public section

set_option autoImplicit false
namespace GSH.Founding
open GSH.Avoider GSH.Mix.Residues
open Mixed Mixed.PacketSpec Mixed.Cold GSH.Dispatch Terminal GSH.Necklaces
open scoped Classical
noncomputable section
variable {A M V E X : Type} {T : Action A M V} {p : Param}
    {U : Beacon.Tables p} {n : Nat} {D : Beacon.Ports U n}
    {K : Service T p} {G : Pinning.Config E K.n K.τ} {S : Station K G}
    {L : Orbit.Lamp A} {a : Orbit.Factors L} {clock : Clock D a}
    {C : Equipment S D L.Q} {μ : Fixture.Products M}

open Geom GSH.Recall GSH.Survey
variable {g : RawScale} {R : Raw A g} {s : GSH.Sites.Scale}
    {Y : Type} {code : Code A M} {length cap len b q i r m : Nat}
    {F : Almanac T R s code length Y}
    {t : Tape A M Y g.d} {E₀ : Terminal.Early L C} {z : Int}

theorem departure :
    Departure T (model R) t i b q r ↔ Departure T R t i b q r :=
  ⟨fun h => ⟨h.size,h.unmarked,h.period,h.endAt,h.last⟩,
   fun h => ⟨h.size,h.unmarked,h.period,h.endAt,h.last⟩⟩

theorem same_far (x : Int) :
    far (T:=T) (R:=model R) b q x t i = far (T:=T) (R:=R) b q x t i := by
  by_cases ok : ∃ r, Departure T R t i b q r
  · obtain ⟨r,k⟩ := ok
    rw [far_at (departure.mpr k),far_at k]
  have no : ¬∃ r, Departure T (model R) t i b q r :=
    fun ⟨r,h⟩ => ok ⟨r,departure.mp h⟩
  unfold far
  simp only [dite_eq_right ok, dite_eq_right no]

theorem same_report (F : Almanac T R s code length Y) :
    (Startup.Reading (reset F)).report m cap z b q t i =
    (Startup.Reading F).report m cap z b q t i := by
  by_cases ok : ∃ r, Departure T R t i b q r
  · obtain ⟨r,k⟩ := ok
    rw [Reading.found _ _ _ _ (departure.mpr k),Reading.found _ _ _ _ k]
    rfl
  have no : ¬∃ r, Departure T (model R) t i b q r :=
    fun ⟨r,h⟩ => ok ⟨r,departure.mp h⟩
  unfold Reading.report
  simp only [dite_eq_right ok, dite_eq_right no]

def convertInput (v : Input A M X s g) : Input A M X s (basic g.d g.positive) :=
  ⟨v.initial,v.all⟩

theorem same_input (F : Almanac T R s code length Y) :
    (Startup.Reading (reset F)).input m cap z t i =
    convertInput ((Startup.Reading F).input m cap z t i) := by
  unfold Reading.input convertInput
  simp only [same_report]; rfl

end
end GSH.Founding
