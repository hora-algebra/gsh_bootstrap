module

public import GSH.Avoider.Factors

@[expose] public section

/-!
Equation (6.2). Soundness compares adjacent factors in an arbitrary
chain with independently chosen witnesses. Completeness chooses a
cut only after the current factor's receiving check is fixed.
Both implications are restricted to the hereditary input language.
-/
set_option autoImplicit false
namespace GSH.Avoider
open scoped Classical
noncomputable section
variable {α M V : Type} {d : Scale} {A : Lang α} {D : Reader α M V}
  {T : Action α M V} {w u v : Word α} {i : Entry V}
  {P Q : Probe V} {x y : V}

namespace Reader
def eligible (D : Reader α M V) (T : Action α M V) (d : Scale) : Entry V → Lang α
  | .inl _, _ => True
  | .inr Q, w => 1000*d.L≤w.length ∧ D.receive T d Q w

theorem end_or_go (h : D.eligible T d i w) :
    D.terminal T d i (D.value T d i w) w ∨ (3000*d.L≤w.length ∧ D.incoming T d i w) := by
  cases i with
  | inl x =>
    rcases Nat.le_total w.length (5000*d.L) with stop|go
    · exact Or.inl ⟨stop,rfl⟩
    exact Or.inr ⟨by omega,trivial⟩
  | inr Q =>
    rcases Nat.le_total w.length (3000*d.L) with stop|go
    · exact Or.inl ⟨h.1,stop,h.2,rfl⟩
    exact Or.inr ⟨go,h.2⟩
end Reader

namespace Inputs
variable (inp : Inputs A T d D) (her : Hereditary A)
include inp her

theorem neighbor (hw : A (u++v)) (sent : D.sender T d i u)
    (begins : (D.system T d).begins Q v) :
    D.value T d i (u++v)=D.value T d (.inr Q) v := by
  obtain ⟨room,receive⟩ := Reader.received begins
  obtain ⟨licensed,J,h,lo,hi,send,left⟩ := inp.sender_full her hw sent room
  have enough := sent.1
  have := d.localData
  have len : (u++v).length=u.length+v.length := List.length_append
  have start := (inp.initial hw (by omega) licensed).1
  have tail : (u++v).drop u.length=v := by simp
  have proper := Reader.receive_site receive room
  have path := inp.boundary her hw start (by omega) (by omega) lo hi send left
    (Q:=Q) (by rwa [tail])
  have endMargin : (Q.offset u.length).pos+d.L≤(u++v).length := by
    change Q.pos+u.length+_≤_
    have := receive.2.1
    omega
  have run := (inp.valid hw).pass start path endMargin
  have suffix := inp.suffix (P:=Q) her hw (show u.length≤(u++v).length by omega)
    (by rwa [tail]) receive.1 (by rw [tail]; have := receive.2.1; omega)
  rw [tail] at suffix
  exact run.trans suffix

theorem sound (chain : (D.system T d).Chain i w y) (hw : A w) :
    D.value T d i w=y := by
  induction chain with
  | endHere h => exact Reader.finished h
  | @next j r a z t y send pads next ih =>
    have eh := Reader.emptyPads pads
    subst z
    simp only [List.nil_append] at *
    exact (inp.neighbor her hw send ((D.system T d).begins_of_chain next)).trans
      (ih (her _ _ hw).2)

theorem progress (hw : A w) (e : D.eligible T d i w) :
    D.terminal T d i (D.value T d i w) w ∨
      ∃ u v Q, D.sender T d i u ∧ w=u++v ∧ 0<u.length ∧ D.eligible T d (.inr Q) v := by
  rcases Reader.end_or_go e with last|⟨long,licensed⟩
  · exact Or.inl last
  have := d.localData
  obtain ⟨start,bound⟩ := inp.initial hw (by omega) licensed
  obtain ⟨c,J,h,Q,least,cap,low,high,send,trial,receive⟩ :=
    inp.split her hw start bound long
  have ready := inp.install her hw least cap (by omega) licensed low high send trial
  exact Or.inr ⟨w.take c,w.drop c,Q,ready,(List.take_append_drop _ _).symm,
    by rw [List.length_take]; omega,by rw [List.length_drop]; omega,receive⟩

theorem complete {i : Entry V} {w : Word α} (hw : A w)
    (e : D.eligible T d i w) : ∃ y, (D.system T d).Chain i w y := by
  rcases inp.progress her hw e with last|⟨u,v,Q,next,eq,short,more⟩
  · exact ⟨_,.endHere last⟩
  have tail : A v := (her u v (eq ▸ hw)).2
  obtain ⟨y,run⟩ := complete tail more
  rw [eq]
  exact ⟨_,.next next (.nil) run⟩
termination_by w.length
decreasing_by rw [eq,List.length_append]; omega

theorem graph_value (hw : A w) (x y : V) :
    (D.system T d).graph x y w ↔ D.value T d (.inl x) w=y := by
  constructor
  · intro accepted
    exact inp.sound her ((D.system T d).chain_of_graph accepted) hw
  intro eq
  obtain ⟨v,run⟩ := inp.complete (i:=.inl x) her hw trivial
  have equal : y=v := eq.symm.trans (inp.sound her run hw)
  rw [equal]
  exact (D.system T d).graph_of_chain run

/-- The factor construction, with the correction equal to the
output entering at zero. The disjoint union of possible receipts
need not be enumerated to bound the graph expressions. -/
theorem graph (hw : A w) (x y : V) :
    (D.system T d).graph x y w ↔
      y=T.plus (T.act x (T.prod w)) (D.value T d (.inl T.zero) w) := by
  rw [inp.graph_value her hw x y,inp.affine hw x,eq_comm]

theorem construction :
    ∃ sys : System α V (Probe V), ∃ γ : Word α → V,
      sys.Bounded (5000*d.L) ∧
      ∀ w, A w → ∀ x y, sys.graph x y w ↔ y=T.plus (T.act x (T.prod w)) (γ w) :=
  ⟨D.system T d,D.value T d (.inl T.zero),D.bounded T d,fun _ h => inp.graph her h⟩

theorem expression (fin : Listed α) :
    ∃ graph : V → V → Lang α, ∃ γ : Word α → V,
      (∀ x y, AtMost 1 (graph x y)) ∧
      ∀ w, A w → ∀ x y, graph x y w ↔ y=T.plus (T.act x (T.prod w)) (γ w) := by
  obtain ⟨sys,γ,small,yes⟩ := inp.construction her
  exact ⟨sys.graph,γ,sys.graph_height fin small,yes⟩
end Inputs
end
end GSH.Avoider
