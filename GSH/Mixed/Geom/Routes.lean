module

public import GSH.Mixed.Geom.Route

@[expose] public section

/-! Chronological routes from and into a genuine single
incidence, after merging any pads on its own support. -/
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

namespace Group

theorem Sender.route (send : Sender K w B) (test : RightTest P w b)
    (link : ToHigh K w B b) :
    ∃ l r m, Route P w (l++[B.run]) r (B.last R) b m := by
  cases link with
  | direct e =>
    obtain ⟨l,r,pos⟩ := List.append_of_mem ((K.mem_runs w).mpr send.good.1)
    exact ⟨l,r,[],.direct (by simpa using pos) e⟩
  | @pads X q joint seq' far =>
    have := joint.ages
    have := K.scales
    have := g.positive
    have edge := test.outgoing.age seq'.end_good.1 ((terminal_last R X q).trans far)
      seq'.end_good.2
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
    exact ⟨l,r,_,.middle ord chain (by rw [Control.next_append];exact next)
      (joint.close P chain.small _)
      (Or.inl (by rw [terminal_last,far];exact test)) joint.junction.symm far⟩

theorem Receiver.route (recv : Receiver K w Q) (test : PriorShape P w a)
    (link : ToLow K w a Q) :
    ∃ l r m, Route P w l (Q.run::r) a (Q.first R) m ∧
      (K.next w .first l).out≤a ∧ (K.next w .first (l++m)).out≤Q.first R ∧
      (∀ F∈m, K.kind (F.count R)=.passive) := by
  cases link with
  | direct e =>
    obtain ⟨l,r,eq⟩ := List.append_of_mem ((K.mem_runs w).mpr recv.good.1)
    have enter := test.incoming.crossed recv.good e eq
    exact ⟨l,r,[],.direct eq e.symm,by omega,by rw [List.append_nil];exact enter,
      fun _ h => by contradiction⟩
  | @pads X q atX seq' joint =>
    have low := test.incoming.age seq'.good atX
    have chain := seq'.clipped joint low
    obtain ⟨l,r,ord⟩ := chain.located
    have start : K.runs w=l++X.run::(q.map Group.run++r) := by
      rw [ord,List.append_assoc];rfl
    have enter := test.incoming.crossed seq'.good atX start
    obtain ⟨u,z⟩ := ends X q
    have last : K.runs w=(l++u)++(terminal X q).run::r := by
      rw [ord,z];simp [List.append_assoc]
    obtain ⟨v,rfl⟩ := joint.following last
    have close := seq'.good.near chain.small (P:=P) (by rw [atX];exact test) start
    refine ⟨l,v,_,.middle ord chain enter close (Or.inr ⟨_,joint,recv.many⟩) atX
      (by rw [←terminal_last,joint.junction]),by omega,?_,?_⟩
    · have valid := K.run_valid w
      rw [start] at valid
      rw [Control.next_append]
      exact seq'.pass joint low recv.many valid.split.2.ready enter
    intro F mem
    apply Classical.byContradiction
    intro active
    have := joint.ages
    have := K.scales
    have := g.positive
    have x := seq'.nonempty_end low (by omega) mem active
    have valid := K.runs_sorted w
    rw [ord] at valid
    have before := (List.pairwise_append.mp valid).2.2 F (List.mem_append_right l mem)
      Q.run List.mem_cons_self
    have yes := (K.mem_runs w).mp (show F∈K.runs w by
      rw [ord];exact List.mem_append_left _ (List.mem_append_right l mem))
    have := K.wide
    have := yes.ordered_aligned recv.good.1 (by omega) (by omega) before
    have := recv.good.bounds
    rw [←terminal_last,joint.junction] at x
    omega

end Group
end
end GSH.Mixed.Geom
