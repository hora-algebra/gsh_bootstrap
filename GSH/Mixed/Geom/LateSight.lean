module

public import GSH.Mixed.Geom.ReadPlan

@[expose] public section

/-! Right-side previews require only a bounded strip around
the final aligned gap.  Neither the distant left end nor a
length in copies is read by this part of the calculation. -/
set_option autoImplicit false
namespace GSH.Mixed.Geom
open GSH.Avoider GSH.High GSH.Mix.Period
open scoped Classical
noncomputable section

variable {α M V D D' : Type} {L : Nat} {g : RawScale} {T : Action α M V}
  {R : Raw α g} {s : GSH.Sites.Scale} {C : Code α M}
  {A : Timeline T R s C L D} {K : Control R} {w : Word α}
  {t : Tape α M D g.d} {F : Run α} {p : Prior} {i j x z : Nat}

open Tape
variable {l m r : List (Run α)} {y : Run α → Prior → D}
  {U Z : Panel K w T t} {a b c n n₂ : Nat}
  {B Q X : Group α} {q : List (Group α)}

variable {G H : Run α} {d k h : Nat} {w' w'' : Word α} {y' : Run α → Prior → D}

namespace Fragment
variable (u : Fragment R w w' a b)
include u

theorem near_anchor (span : F.lo+4*g.d≤F.stop R) (lo : a+4*g.d≤F.stop R)
    (room : F.stop R+K.look≤b) : F.anchor w K=F.anchor w' K := by
  have same : F.Long w K=F.Long w' K :=
    funext fun _ => propext ⟨u.near_long span lo room,u.symm.near_long span lo room⟩
  simp only [Run.anchor,same]

theorem near_plan (span : F.lo+4*g.d≤F.stop R) (lo : a+4*g.d≤F.stop R)
    (room : F.stop R+K.look≤b) (p : Prior) : F.plan K w p=F.plan K w' p := by
  have := K.look_size
  rw [Run.plan,Run.plan,Run.short,Run.short,
    u.near_target span lo (by omega),u.near_anchor span lo room]

theorem near_seal (span : F.lo+4*g.d≤F.stop R) (lo : a+4*g.d≤F.stop R)
    (room : F.stop R+K.look≤b) (p : Prior) :
    F.after K w p=F.after K w' p ∧
      ∀ T : Action α M V, ∀ value : D, F.frame K w p T value=F.frame K w' p T value := by
  constructor
  · simp only [Run.after,Run.output,u.near_plan span lo room p]
  intro T value
  simp only [Run.frame,Run.initial,Run.terminal,Run.deleted,u.near_plan span lo room p]

end Fragment
end
end GSH.Mixed.Geom
