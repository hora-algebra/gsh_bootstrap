module

public import GSH.Boundary.Marks

@[expose] public section

/-! Only the count-table outputs can influence the obligatory
right visit, even in case of a short last copy. -/
set_option autoImplicit false
namespace GSH.Boundary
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

open Mix.Period High
variable {a b a' b' i' j' n₂ : Nat} {w w' : Word A}
    {W : Control R} {o o' : Run A → Prior → Y} {P₀ : Pins W}
    {A₀ : Timeline T R s C L Y} {x₀ : A}
open Mix.Tiles
variable {F' : Almanac T R s C L Y}
    {A₁ : Timeline T R s C L Y}
    {ha : WellFormed L t} {hb : WellFormed L u}
    {α β : Int} {p₁ p₂ c c' : Nat}

variable {U : Panel W w T t} {U' : Panel W w' T u}
    {aa bb nn n₁ i₁ : Nat}


theorem trimOf (right : U.frame.kind.right=true) :
    U.frame.endTrim.val=min (W.trim (U.run.count R))
      (U.run.count R-U.run.short R w)*U.run.q := by
  rw [U.bits.1] at right
  rw [Panel.frame,U.ok.frame_trims.2,U.ok.good.right_trim right]
  simp only [Run.plan]
  by_cases cut : W.trim (U.run.count R) ≤ U.run.count R - U.run.short R w
  · simp only [cut,ite_true,Nat.min_eq_left cut]
    congr 1 <;> omega
  · simp only [cut,ite_false,Nat.min_eq_right (Nat.le_of_not_ge cut)]

theorem same_stop (h : Slide R w w' b bb) (left : Crossing P₀ U a b)
    (right : Crossing P₀ U' aa bb) (d : Due U) (d' : Due U')
    (trim : W.trim (U.run.count R)=W.trim (U'.run.count R)) :
    U.stop+W.coord w' bb=U'.stop+W.coord w b := by
  have e := edgeOf h left right
  have := W.wide
  have same : U.frame.endTrim.val=U'.frame.endTrim.val := by
    rw [trimOf d.1,trimOf d'.1,trim,e.period,
      e.missing U.ok.run (by omega) U'.ok.run]
  have := e.stop
  have := left.crosses.destination
  have := right.crosses.destination
  unfold Panel.nominalStop at *
  omega

structure Occupies (P₀ : Pins W) (o : Run A → Prior → Y)
    (U : Panel W w T t) (a b : Nat) : Prop where
  actual : U.Actual o
  motion : Shifted P₀ w a U.run
  cross : Straddle U a b
  central : Due U → Crossing P₀ U a b

theorem occupies (high : HighOrigin P₀ w o A₀ n a b n₂ i) {U : Panel W w T A₀.text}
    (act : U.Actual o) (motion : Shifted P₀ w a U.run) (cross : Straddle U a b) :
    Occupies P₀ o U a b := by
  refine ⟨act,motion,cross,fun d => ?_⟩
  have := cross.before
  have := cross.after
  have := cross.length
  exact ((high.classify act d.active).resolve_left (by omega)).resolve_left (by omega)

namespace Occupies
variable (left : Occupies P₀ o U a b) (right : Occupies P₀ o' U' aa bb)
include left

theorem central_iff (j : Nat) : CentralEnd (T:=T) P₀ w o t a b j ↔
    Due U ∧ U.stop=W.coord w b+j := by
  constructor
  · rintro ⟨Z,act,c,d,stop⟩
    have := act.same_run left.actual (c.central.on_left left.motion)
    subst Z
    exact ⟨d,stop⟩
  exact fun ⟨d,stop⟩ => ⟨U,left.actual,left.central d,d,stop⟩

include right
theorem central_eq (h : Slide R w w' b bb)
    (kind : W.kind (U.run.count R)=W.kind (U'.run.count R))
    (trim : Due U → W.trim (U.run.count R)=W.trim (U'.run.count R)) (j : Nat) :
    CentralEnd (T:=T) P₀ w o t a b j ↔ CentralEnd (T:=T) P₀ w' o' u aa bb j := by
  have yes : Due U ↔ Due U' := by rw [Due,Due,U.bits.1,U'.bits.1,kind]
  rw [left.central_iff,right.central_iff,←yes]
  exact and_congr_right fun d => by
    have := same_stop h (left.central d) (right.central (yes.mp d)) d (yes.mp d) (trim d)
    omega

end Occupies

end
end GSH.Boundary
