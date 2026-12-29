module

public import GSH.Mixed.Geom.Outgoing

@[expose] public section

/-! High-to-high contacts with an arbitrary physical pad list.
The high-left hypotheses imply the initial port bound. The two
outer count bounds and the turn arithmetic imply every internal
deletion and all the spelling identities, even when the final
support has a right incidence. -/
set_option autoImplicit false
namespace GSH.Mixed.Geom
open GSH.Avoider GSH.High GSH.Mix.Period
open scoped Classical
noncomputable section

variable {α M V D D' : Type} {L : Nat} {g : RawScale} {T : Action α M V}
  {R : Raw α g} {s : GSH.Sites.Scale} {C : Code α M}
  {A : Timeline T R s C L D} {K : Control R} {w : Word α}
  {t u v : Tape α M D g.d} {F : Run α} {p : Prior} {i j x z : Nat}

variable {a b n : Nat} {B : Group α} {q : List (Group α)}
  {l r : List (Run α)} {y : Run α → Prior → D}

structure HighJoin (K : Control R) (w : Word α) (l r : List (Run α))
    (B : Group α) (q : List (Group α)) (a b : Nat) : Prop where
  list : Group.Sequence K w B q
  first : B.first R=a
  last : Group.endAt R B q=b
  order : K.runs w=l++Group.runs B q++r
  left : Incoming K w a
  right : Outgoing K w b

theorem high_join (offset : OffsetCovariant R) (inside : b≤w.length)
    (order : a≤b) (pads : Iter R.pad (part w a b)) (left : Incoming K w a)
    (right : Outgoing K w b) :
    a=b ∨ ∃ l r B q, HighJoin K w l r B q a b := by
  rcases Group.gather offset K order inside pads with direct|⟨B,q,s,e,f⟩
  · exact Or.inl direct
  have chain := s.edges (left.age s.good e)
    (right.age s.end_good.1 ((Group.terminal_last R B q).trans f) s.end_good.2)
  obtain ⟨l,r,pos⟩ := chain.located
  exact Or.inr ⟨l,r,B,q,s,e,f,pos,left,right⟩

namespace HighJoin
variable (h : HighJoin K w l r B q a b)
include h

theorem chain : Group.Chain K w B q :=
  h.list.edges (h.left.age h.list.good h.first)
    (h.right.age h.list.end_good.1 ((Group.terminal_last R B q).trans h.last) h.list.end_good.2)

theorem step : B.run.Ready K w (K.next w .first l) := by
  have valid := K.run_valid w
  rw [h.order] at valid
  exact valid.split.1.split.2.ready

theorem enter : (K.next w .first l).out≤B.first R := by
  have ord := h.order
  rw [List.append_assoc] at ord
  exact h.left.crossed h.list.good h.first ord

theorem join : Join K w l (Group.runs B q) r a b := by
  rw [←h.first,←h.last]
  exact Join.chain h.chain h.order h.enter

theorem letters (T : Action α M V) (y : Run α → Prior → D)
    (enough : b≤n) (after : (K.next w .first (l++Group.runs B q)).out ≤ n) :
    Tape.letters (K.interval w T y .first (l++Group.runs B q) n) =
      Tape.letters (K.interval w T y .first l a) ++ part w b n := by
  rw [Control.next_append] at after
  rw [Control.interval_append,Tape.letters_append,
    h.chain.representative h.step h.enter after (Nat.le_trans (Nat.le_of_eq h.last) enough) T y,
    h.first,h.last,Control.interval,Tape.letters_append,Tape.letters_plain,List.append_assoc]

theorem contact (T : Action α M V) (y : Run α → Prior → D) :
    Tape.headAt (K.interval w T y .first l a)=Join.contact K w l a := by
  have valid := K.run_valid w
  rw [h.order] at valid
  have := h.list.good.bounds
  have := h.first
  have size := valid.split.1.split.1.interval_length T y
    (Nat.le_trans h.enter (Nat.le_of_eq h.first)) (by omega)
  simp only [show Prior.first.out=0 from rfl,Nat.zero_add] at size
  unfold Tape.headAt Join.contact
  omega

end HighJoin
end
end GSH.Mixed.Geom
