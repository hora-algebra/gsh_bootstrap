module

public import GSH.Mixed.Geom.TwinShield
public import GSH.Mixed.Geom.TrialLow

@[expose] public section

/-! The reference-word reading at a legal high receiver is
itself a genuine bilateral reading. The comparison can
therefore use the same geometry on the two completions. -/
set_option autoImplicit false
namespace GSH.Mixed.Trial
open GSH.Avoider GSH.Pay
open scoped Classical
noncomputable section

variable {α V I : Type} {g : RawScale} {R : Raw α g}
    {w u z t : Word α} {p q h v : Nat} {a : Region}
    {i : V ⊕ I} {l r : I}

open Geom
variable {K : Control R} {P : Pins K} {J : Book α V I}
  {L H : Cut α} {B Q X : Group α} {d b c n : Nat}


theorem Band.same (yes : Band P H) (w : Word α) :
    Slide R (H.apply w) (H.apply w) H.b H.b := by
  have ahead := yes.ahead
  have bound : H.b ≤ (H.apply w).length := by
    rw [Cut.apply,List.length_append,List.length_take,Nat.min_eq_left
      (Nat.le_trans (Nat.le_trans (Nat.le_add_right ..) ahead) H.high)]
    omega
  exact ⟨P.covariant,bound,bound,rfl⟩

theorem Band.east (yes : Band P H) (e : East R H w) :
    EastBand P (H.apply w) H.b :=
  yes.received e (yes.same w)

theorem Band.west (yes : Band P H) (w : Word α) :
    WestBand P (H.apply w) H.b := by
  have b := yes.sent [] w
  rw [Cut.join,yes.none,List.nil_append] at b
  exact b

theorem Band.self (yes : Band P H) (e : East R H w) :
    HighMeeting K (H.apply w) (H.b-reach g) H.b H.b (H.b+reach g) := by
  apply meet (yes.west w) (yes.east e) (Nat.le_refl _)
  simp only [part,Nat.sub_self,List.take_zero]
  exact .nil

variable {M J' D : Type} {T : Action α M J'} {x x' : Tape α M D g.d}
  {y y' : Run α → Prior → D} {n₂ : Nat}

theorem Band.lit (yes : Band P H) (e : East R H w)
    (text : x=K.project (H.apply w) T y) :
    LitSuffix T K (H.apply w) H.b y x :=
  (yes.self e).light (yes.west w).left.shape (yes.east e) text

theorem Band.twin (yes : Band P H) (e : East R H w)
    (same : Slide R u (H.apply w) b H.b)
    (lit : LitSuffix T K u b y x)
    (text : x'=K.project (H.apply w) T y')
    (inv : Copies K u (H.apply w) b H.b y y') :
    TwinSuffix T K u (H.apply w) b H.b y y' x x' :=
  ⟨lit,yes.lit e text,same,inv⟩

end
end GSH.Mixed.Trial
