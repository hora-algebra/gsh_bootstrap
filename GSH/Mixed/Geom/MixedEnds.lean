module

public import GSH.Mixed.Geom.SingleBounds

@[expose] public section

/-! The two unlike high/low projections. The chain variable is
the middle list only, after merging pads into the respective
low support whenever possible. -/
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
variable {B Q X : Group α} {l m r : List (Run α)} {q : List (Group α)}
  {y : Run α → Prior → D} {a b : Nat}

inductive ToHigh (K : Control R) (w : Word α) (B : Group α) (b : Nat) : Prop where
  | direct : B.last R=b → ToHigh K w B b
  | pads {X : Group α} {q : List (Group α)} :
      Meets K w B X → Sequence K w X q → endAt R X q=b → ToHigh K w B b

inductive ToLow (K : Control R) (w : Word α) (a : Nat) (Q : Group α) : Prop where
  | direct : Q.first R=a → ToLow K w a Q
  | pads {X : Group α} {q : List (Group α)} :
      X.first R=a → Sequence K w X q → Meets K w (terminal X q) Q → ToLow K w a Q

theorem Sender.high (send : Sender K w B) (out : Outgoing K w b) (route : ToHigh K w B b) :
    ∃ l m r, Join K w (l++[B.run]) m r (B.last R) b := by
  cases route with
  | direct e =>
    obtain ⟨l,r,eq⟩ := List.append_of_mem ((K.mem_runs w).mpr send.good.1)
    refine ⟨l,[],r,?_⟩
    rw [e]
    exact Join.direct (by simpa using eq) b
  | @pads X q joint seq' far =>
    have := joint.ages
    have := K.scales
    have := g.positive
    have edge := out.age seq'.end_good.1 ((terminal_last R X q).trans far) seq'.end_good.2
    have chain := seq'.edges (by omega) edge
    obtain ⟨u,r,ord⟩ := chain.located
    have start : K.runs w=u++X.run::(q.map Group.run++r) := by
      rw [ord,List.append_assoc];rfl
    obtain ⟨l,rfl⟩ := joint.previous start
    have valid := K.run_valid w
    rw [start,List.append_assoc,List.singleton_append] at valid
    have ready := valid.split.2.ready
    have next := joint.next (seq'.good.many seq'.positive) send.short
      (send.enter ready) send.free ready
    refine ⟨l,runs X q,r,?_⟩
    rw [joint.junction,←far]
    exact Join.chain chain ord (by rw [Control.next_append];exact next)

theorem Receiver.high (recv : Receiver K w Q) (inc : Incoming K w a) (route : ToLow K w a Q) :
    ∃ l m r, Join K w l m (Q.run::r) a (Q.first R) ∧
      (K.next w .first (l++m)).out≤Q.first R := by
  cases route with
  | direct e =>
    obtain ⟨l,r,eq⟩ := List.append_of_mem ((K.mem_runs w).mpr recv.good.1)
    refine ⟨l,[],r,?_,?_⟩
    · rw [e]
      exact Join.direct eq a
    · rw [List.append_nil]
      exact inc.crossed recv.good e eq
  | @pads X q atX seq' joint =>
    have low := inc.age seq'.good atX
    have chain := seq'.clipped joint low
    obtain ⟨l,r,ord⟩ := chain.located
    have start : K.runs w=l++X.run::(q.map Group.run++r) := by
      rw [ord,List.append_assoc];rfl
    have enter := inc.crossed seq'.good atX start
    obtain ⟨u,z⟩ := ends X q
    have last : K.runs w=(l++u)++(terminal X q).run::r := by
      rw [ord,z];simp [List.append_assoc]
    obtain ⟨v,rfl⟩ := joint.following last
    refine ⟨l,runs X q,v,?_,?_⟩
    · rw [←atX,←joint.junction,terminal_last]
      exact Join.chain chain ord enter
    · have valid := K.run_valid w
      rw [start] at valid
      rw [Control.next_append]
      exact seq'.pass joint low recv.many valid.split.2.ready enter

end Group
end
end GSH.Mixed.Geom
