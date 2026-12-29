module

public import GSH.Mixed.Geom.LongSight

@[expose] public section

/-! The entire plan, including unshortened cases, is stable
under any change beyond the advertised preview. -/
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

theorem raw (lo : a≤i) (middle : i≤j) (hi : j≤b) :
    part w i j=part w' i j := by
  rw [←cut_line R.letter w middle (Nat.le_trans hi u.left),
    ←cut_line R.letter w' middle (Nat.le_trans hi u.right),
    cut_sub u.agree (by omega) (by omega)]

theorem anchor (support : F.Yes R w (2*K.pre)) (lo : a=0 ∨ a<F.lo)
    (room : F.stop R+K.look≤b) : F.anchor w K=F.anchor w' K := by
  have := g.positive
  have := K.wide
  have := K.look_size
  have := support.inner (by omega)
  have := support.small
  have right := u.yes support lo (by omega)
  rcases F.anchor_cases w K with none|hit
  · rcases F.anchor_cases w' K with same|through
    · exact none.trans same.symm
    exact Run.Long.anchor_eq support (by omega) (u.symm.long right (by omega) room through)
  exact (Run.Long.anchor_eq right (by omega) (u.long support (by omega) room hit)).symm

theorem plan (support : F.Yes R w (2*K.pre)) (lo : a=0 ∨ a<F.lo)
    (room : F.stop R+K.look≤b) (p : Prior) : F.plan K w p=F.plan K w' p := by
  have := K.look_size
  rw [Run.plan,Run.plan,Run.short,Run.short,
    u.target support lo (by omega),u.anchor support lo room]

theorem after (support : F.Yes R w (2*K.pre)) (lo : a=0 ∨ a<F.lo)
    (room : F.stop R+K.look≤b) (p : Prior) : F.after K w p=F.after K w' p := by
  simp only [Run.after,Run.output,u.plan support lo room p]

theorem frame (support : F.Yes R w (2*K.pre)) (lo : a=0 ∨ a<F.lo)
    (room : F.stop R+K.look≤b) (p : Prior) (T : Action α M V) (value : D) :
    F.frame K w p T value=F.frame K w' p T value := by
  simp only [Run.frame,Run.initial,Run.terminal,Run.deleted,u.plan support lo room p]

theorem step (support : F.Ready K w p) (lo : a=0 ∨ a<F.lo)
    (room : F.stop R+K.look≤b) (past : a≤p.out)
    (value : y F p=y' F p) (T : Action α M V) :
    K.step w T y p F=K.step w' T y' p F := by
  have := support.early
  rw [Control.step,Control.step,u.frame support.run lo room,value,
    u.raw past support.early.1 (by omega)]

end Fragment
end
end GSH.Mixed.Geom
