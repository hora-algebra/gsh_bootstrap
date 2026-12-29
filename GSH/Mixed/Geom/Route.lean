module

public import GSH.Mixed.Geom.SingleSeam

@[expose] public section

/-! A displacement with an optional intervening chain. The two
outer arms may come from different services. Internal proofs use
precisely the entering inequality and the first/last mark bounds. -/
set_option autoImplicit false
namespace GSH.Mixed.Geom
open GSH.Avoider GSH.High GSH.Mix.Period
open scoped Classical
noncomputable section

variable {α M V D D' : Type} {L : Nat} {g : RawScale} {T : Action α M V}
  {R : Raw α g} {s : GSH.Sites.Scale} {C : Code α M}
  {A : Timeline T R s C L D} {K : Control R} {w : Word α}
  {t u v : Tape α M D g.d} {F : Run α} {p : Prior} {i j x z : Nat}

open Tape
variable {l m r : List (Run α)} {y : Run α → Prior → D}
  {U Z : Panel K w T t} {a b c n n₂ : Nat}
  {B Q X : Group α} {q : List (Group α)} {P : Pins K}

inductive Route (P : Pins K) (w : Word α) (l r : List (Run α)) (a b : Nat) :
    List (Run α) → Prop where
  | direct : K.runs w=l++r → a=b → Route P w l r a b []
  | middle {X : Group α} {q : List (Group α)} :
      K.runs w=l++Group.runs X q++r → Group.Chain K w X q →
      (K.next w .first l).out≤X.first R →
      Group.Close K w X (K.next w .first l) →
      Group.Tail P w (Group.terminal X q) →
      X.first R=a → Group.endAt R X q=b → Route P w l r a b (Group.runs X q)

theorem Group.Chain.last_good (h : Group.Chain K w X q) : (Group.terminal X q).Good K w := by
  induction h with
  | final h _ => exact h
  | cons _ _ _ _ _ ih => exact ih

namespace Route
variable (h : Route P w l r a b m)
include h

theorem join : Join K w l m r a b := by
  cases h with
  | direct pos eq => rw [eq];exact Join.direct pos _
  | middle pos chain enter _ _ eq eq' =>
    rw [←eq,←eq']
    exact Join.chain chain pos enter

theorem valid : K.Valid w .first (l++m) ∧ K.Valid w (K.next w .first (l++m)) r := by
  have v := K.run_valid w
  rw [h.join.order] at v
  exact v.split

theorem marks (act : U.Actual y) (member : U.run∈m) (mark : U.Explicit x) :
    (x:Int)≤Join.contact K w l a ∧ Join.contact K w l a≤(x:Int)+seamMargin K := by
  cases h with
  | direct => contradiction
  | middle pos chain enter close tail eq _ =>
    obtain ⟨Q,_,e,trace⟩ := chain.track enter close tail pos act member
    rw [←eq]
    exact trace.marked e mark

theorem drift (past : b≤x) :
    K.drift w x (K.next w .first l) m=K.loss w (K.next w .first l) m := by
  have step := h.valid.1.split.2
  cases h with
  | direct => rfl
  | middle _ chain enter _ _ _ e =>
    exact chain.drift step.ready enter (by omega)

theorem interval (T : Action α M V) (y : Run α → Prior → D)
    (exit : (K.next w .first (l++m)).out≤b) :
    letters (K.interval w T y .first (l++m) b) =
      letters (K.interval w T y .first l a) := by
  have step := h.valid.1.split.2
  cases h with
  | direct _ mid => rw [List.append_nil,mid]
  | middle _ chain enter _ _ left right =>
    rw [Control.next_append] at exit
    rw [Control.interval_append,letters_append,
      chain.representative step.ready enter exit (Nat.le_of_eq right) T y,
      left,right,Control.interval,letters_append,letters_plain]
    simp [part]

theorem on_left {r' : List (Run α)} (guard : CoverLeft R w n a)
    (ok : Q.Good K w) (first : Q.first R=b)
    (endAt : r=Q.run::r') : SameEnd R l n := by
  subst r
  cases h with
  | direct pos e =>
    rw [←e] at first
    rw [←first] at guard
    exact guard.prefix ok pos
  | @middle X q pos chain _ _ _ e _ =>
    rw [←e] at guard
    rw [List.append_assoc] at pos
    exact guard.prefix chain.good (r:=q.map Group.run++Q.run::r') pos

theorem suffix {l' : List (Run α)} (guard : CoverRight R w b n₂)
    (ok : B.Good K w) (last : B.last R=a)
    (start : l=l'++[B.run]) : Unchanged R r n₂ := by
  subst l
  cases h with
  | direct pos e =>
    rw [e] at last
    rw [←last] at guard
    rw [List.append_assoc,List.singleton_append] at pos
    exact guard.suffix ok pos
  | @middle X q pos chain _ _ _ _ e =>
    obtain ⟨a,eq⟩ := Group.ends X q
    have point := (Group.terminal_last R X q).trans e
    rw [←point] at guard
    have tail : K.runs w=((l'++[B.run])++a)++(Group.terminal X q).run::r := by
      rw [pos,eq];simp [List.append_assoc]
    exact guard.suffix chain.last_good tail

end Route
end
end GSH.Mixed.Geom
