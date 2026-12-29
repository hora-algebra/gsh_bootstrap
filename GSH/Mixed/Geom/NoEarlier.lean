module

public import GSH.Mixed.Geom.Contacts

@[expose] public section

/-! At a high-left/low-right contact, every earlier active
support ends strictly before the projected gap, even with a
terminal trim. Thus it cannot be the unintended mate. -/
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

theorem Incoming.unarmed (inc : Incoming K w a) (yes : F.Yes R w (2*K.pre))
    (reach : a≤F.stop R) (short : F.hi<a+2*g.d) :
    K.kind (F.count R)=.passive := by
  have := K.scales
  have := K.margins
  have := g.positive
  have := yes.inner (by omega)
  have := yes.offset
  have := yes.span
  cases inc with
  | @ordinary s i align key left right =>
    exact (yes.no_key align (by omega) (by omega) key).elim
  | @shifted G ok left right top =>
    have eq := ok.unique yes (by omega)
    subst G
    have less : F.stop R<F.pos R (2*g.base+2*g.d) := by
      rw [F.pos_add]
      have := Nat.le_mul_of_pos_right (2*g.d) yes.positive
      omega
    have count : F.count R<2*g.base+2*g.d :=
      Nat.lt_of_not_ge (fun t => Nat.not_le_of_gt less (Run.pos_mono t))
    apply Classical.byContradiction
    intro active
    have := K.onset _ active
    have := Nat.mod_le (F.count R) g.period
    omega

theorem Route.previous (link : Route P w l (Q.run::r) a (Q.first R) m)
    (good : Q.Good K w) (mem : F∈l) :
    F.hi<a+2*g.d := by
  have order := K.runs_sorted w
  have yes := (K.mem_runs w).mp (show F∈K.runs w by
    rw [link.join.order,List.append_assoc];exact List.mem_append_left _ mem)
  have := K.wide
  cases link with
  | direct ord eq =>
    rw [ord] at order
    have earlier := (List.pairwise_append.mp order).2.2 F mem Q.run List.mem_cons_self
    have := yes.ordered good.1 (by omega) earlier
    have := good.bounds
    omega
  | @middle X q ord chain enter close tail first last =>
    rw [ord,List.append_assoc] at order
    have earlier := (List.pairwise_append.mp order).2.2 F mem X.run List.mem_cons_self
    have := yes.ordered chain.good.1 (by omega) earlier
    have := chain.good.bounds
    omega

namespace Group.Receiver
variable (recv : Receiver K w Q)
include recv

theorem previous (inc : Incoming K w a) (link : Route P w l (Q.run::r) a (Q.first R) m)
    (guard : CoverLeft R w n a) (room : n+3*g.d<a)
    (act : U.Actual y) (mem : U.run∈l) (active : U.frame.kind≠.passive) :
    (U.nominalStop:Int)<Join.contact K w l a := by
  apply Int.lt_of_not_ge
  intro reach
  unfold Join.contact at reach
  have := U.geometry
  have pos := link.join.order
  rw [List.append_assoc] at pos
  have safe := link.on_left guard recv.good rfl rfl
  have := act.early pos safe mem (by omega)
  have := U.leave
  unfold Panel.nominalStop at reach
  exact active (inc.unarmed U.ok.run (by omega) (link.previous recv.good mem))

theorem impossible (test : PriorShape P w a) (link : ToLow K w a Q)
    (guard : CoverLeft R w n a) (room : n+3*g.d<a)
    (left : U.Actual y) (active : U.frame.kind≠.passive)
    (right : Z.Actual y) (e : Z.run=Q.run) (before : U.stop≤Z.start) :
    (U.nominalStop:Int)<Z.fromRight Q.x := by
  obtain ⟨l,r,m,route,_,exit,cold⟩ := recv.route test link
  have pos := route.join.order
  have mem := (K.mem_runs w).mpr U.ok.run
  rw [pos] at mem
  rw [←e] at pos
  have atZ := right.from_head pos
  have eq := route.join.receiver atZ e rfl
  rw [←e] at eq
  have := K.scales
  have := g.positive
  have := (recv.long e (by rw [atZ.fromPrior];exact exit))
  rcases List.mem_append.mp mem with earlier|later
  · rcases List.mem_append.mp earlier with prior|middle
    · rw [Panel.fromRight,eq]
      exact recv.previous test.incoming route guard room left prior active
    exact (active (cold _ middle)).elim
  rw [←e] at later
  rcases List.mem_cons.mp later with self|other
  · have := left.same_run right self
    subst U
    omega
  have := left.after pos atZ other
  have := U.bounds
  omega

end Group.Receiver
end
end GSH.Mixed.Geom
