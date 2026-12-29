module

public import GSH.Mixed.Geom.ExitChain

@[expose] public section

/-!
The unlike low-to-low case of (12.5), including exact chronology
and the entering bound on the receiving side. The middle list
is allowed to be empty and neither low endpoint needs to erase
a turn of its own.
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
variable {B Q X : Group α} {l m r : List (Run α)} {q : List (Group α)} {y : Run α → Prior → D}

inductive Between (K : Control R) (w : Word α) (B Q : Group α) : Prop where
  | direct : Meets K w B Q → Between K w B Q
  | pads {X : Group α} {q : List (Group α)} : Meets K w B X → Sequence K w X q →
      Meets K w (terminal X q) Q → Between K w B Q

structure Pair (K : Control R) (w : Word α) (B Q : Group α) : Prop where
  send : Sender K w B
  recv : Receiver K w Q
  middle : Between K w B Q

structure Passage (K : Control R) (w : Word α) (B Q : Group α)
    (l m r : List (Run α)) : Prop where
  join : Join K w (l++[B.run]) m (Q.run::r) (B.last R) (Q.first R)
  arrive : (K.next w .first ((l++[B.run])++m)).out≤Q.first R

namespace Pair
variable (pair : Pair K w B Q)
include pair

theorem passage : ∃ l m r, Passage K w B Q l m r := by
  have valid := K.run_valid w
  cases pair.middle with
  | direct near =>
    obtain ⟨u,r,pos⟩ := List.append_of_mem ((K.mem_runs w).mpr near.right.1)
    obtain ⟨l,rfl⟩ := near.previous pos
    have good := pos
    rw [List.append_assoc,List.singleton_append] at good
    rw [good] at valid
    have ready := valid.split.2.ready
    have passed := near.next pair.recv.many pair.send.short (pair.send.enter ready)
      pair.send.free ready
    refine ⟨l,[],r,?_,?_⟩
    · rw [near.junction]
      exact Join.direct pos _
    · rw [List.append_nil,Control.next_append]
      exact passed
  | @pads X q before groups after =>
    obtain ⟨l,r,pos⟩ := groups.between before after
    have raw : K.runs w=l++B.run::(runs X q++Q.run::r) := by
      rw [pos];simp [List.append_assoc]
    rw [raw] at valid
    have ready := valid.split.2.ready
    have pass := before.next (groups.good.many groups.positive) pair.send.short
      (pair.send.enter ready) pair.send.free ready
    have enter : (K.next w .first (l++[B.run])).out≤X.first R := by
      rw [Control.next_append]
      exact pass
    have := K.scales
    have := g.positive
    have := before.ages
    have left : X.x<2*g.base := by omega
    refine ⟨l,runs X q,r,?_,?_⟩
    · have ends : endAt R X q=Q.first R := by rw [←terminal_last,after.junction]
      rw [before.junction,←ends]
      exact Join.chain (groups.clipped after left) pos enter
    · rw [Control.next_append,Control.next_append]
      exact groups.pass after left pair.recv.many
        (ready.after_ready before.right.1 before.earlier) pass

theorem contacts (e : t=K.project w T y) :
    ∃ (U Z : Panel K w T t), U.Actual y ∧ Z.Actual y ∧ U.run=B.run ∧ Z.run=Q.run ∧
      U.fromLeft B.y=Z.fromRight Q.x ∧
      U.stop≤U.fromLeft B.y ∧ U.fromLeft B.y≤U.stop+3*(g.d:Int) ∧
      Z.start≤Z.fromRight Q.x ∧ Z.fromRight Q.x≤Z.start+2*(g.d:Int) := by
  obtain ⟨l,m,r,h⟩ := pair.passage
  have left : K.runs w=l++B.run::(m++Q.run::r) := by rw [h.join.order];simp [List.append_assoc]
  obtain ⟨U,hu,u⟩ := Panel.at_list e left
  obtain ⟨Z,hz,z⟩ := Panel.at_list e h.join.order
  have enter : Z.prior.out≤Q.first R := by rw [hz.fromPrior];exact h.arrive
  refine ⟨U,Z,⟨_,_,hu⟩,⟨_,_,hz⟩,u,z,?_⟩
  cases pair.middle with
  | direct soon => exact h.join.full hu hz soon soon u z rfl rfl pair.send.active pair.send.free enter
  | pads before _ after =>
    exact h.join.full hu hz before after u z rfl rfl pair.send.active pair.send.free enter

end Pair
end Group
end
end GSH.Mixed.Geom
