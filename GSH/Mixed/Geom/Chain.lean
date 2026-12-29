module

public import GSH.Mixed.Geom.Reposition

@[expose] public section

/-!
Entire chains of groups without a low endpoint. Smallness is
the high-side count bound. No bound on chain length is used.
The proof shifts the last erasure first, using the induction
hypothesis for the suffix before applying the one-step move.
-/
set_option autoImplicit false
namespace GSH.Mixed.Geom
open GSH.Avoider GSH.High GSH.Mix.Period
open scoped Classical
noncomputable section

variable {α M V D D' : Type} {L : Nat} {g : RawScale} {T : Action α M V}
  {R : Raw α g} {s : GSH.Sites.Scale} {C : Code α M}
  {A : Timeline T R s C L D} {K : Control R} {w : Word α}
  {t u v : Tape α M D g.d} {F : Run α} {p : Prior} {i j x z : Nat}

namespace Group
variable {B Q : Group α} {l r : List (Group α)} {n : Nat}

def endAt (R : Raw α g) : Group α → List (Group α) → Nat
  | B, [] => B.last R
  | _, Q::l => endAt R Q l

def runs (B : Group α) (l : List (Group α)) := B.run::l.map Group.run

inductive Chain (K : Control R) (w : Word α) : Group α → List (Group α) → Prop where
  | final {B : Group α} : B.Good K w → B.Small g → Chain K w B []
  | cons {B Q : Group α} {l : List (Group α)} :
      Meets K w B Q → B.Small g → B.Free K → Q.Many K →
      Chain K w Q l → Chain K w B (Q::l)

namespace Chain
variable (h : Chain K w B l)
include h

theorem good : B.Good K w := by cases h with | final a _ => exact a | cons a => exact a.left

theorem small : B.Small g := by cases h <;> assumption

theorem extent : B.last R≤endAt R B l ∧ endAt R B l≤w.length := by
  induction h with
  | final a _ => exact ⟨Nat.le_refl _,by rw [endAt];have := a.bounds;omega⟩
  | @cons B Q l m _ _ _ _ ih =>
    rw [endAt]
    have := m.junction
    have := m.right.bounds
    omega

theorem valid (ready : B.run.Ready K w p) : K.Valid w p (runs B l) := by
  induction h generalizing p with
  | final => exact .cons ready .nil
  | cons m _ _ _ _ ih =>
    exact .cons ready (ih (ready.after_ready m.right.1 m.earlier))

theorem loss (ready : B.run.Ready K w p) (enter : p.out≤B.first R) :
    B.first R+K.loss w p (runs B l)=endAt R B l := by
  induction h generalizing p with
  | final a s =>
    rw [runs,List.map_nil,Control.loss,Control.loss,Nat.add_zero,endAt]
    exact a.loss s enter
  | @cons B Q l m s free many _ ih =>
    have short := show B.x+B.y<g.period by unfold Small at s;have := K.scales;omega
    have pass := m.next many short enter free ready
    have step := ready.after_ready m.right.1 m.earlier
    have after := ih step pass
    change _+K.loss w p (B.run :: runs Q l)=endAt R Q l
    rw [Control.loss,←Nat.add_assoc,m.left.loss s enter,m.junction,after]

theorem representative (ready : B.run.Ready K w p) (enter : p.out≤B.first R)
    (later : (K.next w p (runs B l)).out≤n) (enough : endAt R B l≤n)
    (T : Action α M V) (y : Run α → Prior → D) :
    Tape.letters (K.interval w T y p (runs B l) n) =
      part w p.out (B.first R) ++ part w (endAt R B l) n := by
  induction h generalizing p with
  | @final B a s =>
    change B.run.output K w p≤n at later
    change B.last R≤n at enough
    rw [runs,List.map_nil,Control.interval_cons,Tape.letters_append]
    change Tape.letters _ ++ Tape.letters ([]++Tape.plain _) = _
    rw [List.nil_append,Tape.letters_plain]
    exact a.shift_step s enter ready later enough T y
  | @cons B Q l m s free many _ ih =>
    have short := show B.x+B.y<g.period by unfold Small at s;have := K.scales;omega
    have pass := m.next many short enter free ready
    have step := ready.after_ready m.right.1 m.earlier
    have after := ih step pass later enough
    change Tape.letters (K.interval w T y p (B.run::runs Q l) n) = _
    rw [Control.interval_cons,Tape.letters_append,after,←List.append_assoc,←m.junction]
    change Tape.letters _ ++ part w (B.run.output K w p) (B.last R) ++ _ = _
    rw [m.left.shift_step s enter ready (m.output many short enter free ready) (Nat.le_refl _) T y]
    simp only [part,Nat.sub_self,List.take_zero,List.append_nil,endAt]

end Chain
end Group
end
end GSH.Mixed.Geom
