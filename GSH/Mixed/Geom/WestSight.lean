module

public import GSH.Mixed.Geom.WestList
public import GSH.Mixed.Geom.SingleSeam

@[expose] public section

/-! Availability of the short preview at a genuine sending
edge. For any missing longer preview the turn count is zero
by the exterior test. -/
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

variable {G H : Run α} {d k : Nat} {w' w'' : Word α} {y' : Run α → Prior → D}
variable {P : Pins K} {e : Nat} {l' r' : List (Run α)}

theorem PriorShape.window (shape : PriorShape P w a) (yes : F.Yes R w (2*K.pre))
    (early : F.hi<a) : F.stop R+20*g.d≤a := by
  have := K.wide
  have := g.positive
  have := yes.extent (by omega)
  have := yes.inner (by omega)
  cases shape with
  | @ordinary s i align key left right =>
    apply Nat.le_of_not_gt
    intro bad
    exact yes.no_key align (by omega) (by omega) key
  | @shifted G shift =>
    have := shift.past
    have := shift.live
    have := shift.support.offset
    have := shift.support.small
    by_cases prior : F.Before G
    · have := yes.ordered shift.support (by omega) prior
      omega
    unfold Run.Before at prior
    have eq := shift.support.unique yes (by omega)
    subst G
    omega

structure WestSight (K : Control R) (w : Word α) (a : Nat) : Prop where
  live : a≤w.length
  past : ∀ F : Run α, F.Yes R w (2*K.pre) → F.hi<a → F.stop R+20*g.d≤a
  full : ∀ F : Run α, F.Yes R w (2*K.pre) → F.hi<a → g.period≤F.count R → F.stop R+K.look≤a

theorem PriorShape.sight (shape : PriorShape P w a) (live : a≤w.length)
    (guard : CoverLeft R w n a) (room : n+g.base≤a) : WestSight K w a := by
  refine ⟨live,fun _ => shape.window,?_⟩
  intro F yes early count
  obtain ⟨_,d,k,bare,short,front⟩ := guard
  have := K.look_size
  have := K.wide
  have := g.positive
  have := yes.inner (by omega)
  apply Nat.le_of_not_gt
  intro late
  have := bare.ends yes (by omega) (by omega) (by omega)
  omega

structure FixedPlan (K : Control R) (w w' : Word α) (F : Run α) : Prop where
  after : ∀ p, F.after K w p=F.after K w' p
  frame : ∀ (p : Prior) {M V D : Type} (T : Action α M V) (z : D),
    F.frame K w p T z=F.frame K w' p T z
  erased : ∀ p, (F.plan K w p).del K=(F.plan K w' p).del K

theorem WestSight.fixed (see : WestSight K w a) (u : Fragment R w w' 0 a)
    (yes : F.Yes R w (2*K.pre)) (early : F.hi<a) : FixedPlan K w w' F := by
  by_cases large : g.period≤F.count R
  · have room := see.full F yes early large
    exact ⟨u.after yes (.inl rfl) room,fun p _ _ _ T z =>
      u.frame yes (.inl rfl) room p T z,fun p => by rw [u.plan yes (.inl rfl) room p]⟩
  have small : F.count R<g.period := Nat.lt_of_not_ge large
  have short : F.short R w=F.short R w' := by
    rw [Run.short,Run.short,u.target yes (.inl rfl) (see.past F yes early)]
  have zero (z : Word α) (p : Prior) : (F.plan K z p).del K=0 := Plan.del_lt small
  have ends (p : Prior) : (F.plan K w p).v K=(F.plan K w' p).v K := by
    unfold Plan.v Plan.chosen
    rw [zero,zero]
    simp only [Run.plan,short,ite_true]
  refine ⟨fun p => by simp only [Run.after,Run.output,ends p],?_,fun p => by rw [zero,zero]⟩
  intro p M V D T z
  simp only [Run.frame,Run.initial,Run.terminal,Run.deleted,Plan.extra,Plan.stamp,Plan.copies,
    Plan.e,ends p,zero,Nat.lt_irrefl,false_and,and_false]
  rfl

end
end GSH.Mixed.Geom
