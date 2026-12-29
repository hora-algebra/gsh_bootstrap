module

public import GSH.Avoider.Survivor

@[expose] public section

/-!
Reconstruct the deterministic future from a settled strict prefix,
the received record, and the genuine instruction at the seam.
The only additional algebra beyond action associativity is literal
multiplication across consecutive intervals. No inverse is needed.
-/
set_option autoImplicit false
namespace GSH.Avoider.Chart
open scoped Classical
noncomputable section
variable {α M V : Type} {d : Scale} (C : Chart d M V) (T : Action α M V)
  {P S B Q U : Probe V} {n m a b q z : Nat} {past : Option (Prior M V)}

theorem after_index {W : Forecast} :
    C.covered (C.theta (C.walk T B a).pos) (C.bit (C.walk T B a).pos) W q ↔
      ∀ b, a<b → (C.walk T B b).pos<q → W.has (C.instruction (C.walk T B b)).u := by
  rw [C.covered_at]
  constructor
  · intro all b lt early
    rw [C.walk_pos] at all
    have h := all (b-a) (by omega)
    rw [←C.orbit_add,Nat.add_sub_of_le (Nat.le_of_lt lt)] at h
    rw [C.walk_pos] at early
    unfold instruction
    rw [C.walk_pos]
    exact h early
  intro all b pos early
  have h := all (a+b) (by omega)
  rw [C.walk_pos,←C.orbit_add] at early ⊢
  unfold instruction at h
  rw [C.walk_pos] at h
  exact h early

theorem offset_reference (old : C.pending T B n a) :
    C.located (C.orbit (C.walk T B n).pos ((C.stash T B n a).remaining.val+1))
      (C.stash T B n a).packet.rank q ↔
    C.aim (C.theta (C.walk T B a).pos) (C.instruction (C.walk T B a)).packet q := by
  rw [C.aim_at (p:=(C.walk T B a).pos) (r:=(C.instruction (C.walk T B a)).packet) rfl,←C.walk_pos T,←C.walk_add,
    C.countdown T old,←C.walk_pos T,←C.walk_add]
  rfl


namespace Valid
variable {C T} (ok : C.Valid)
include ok

theorem residual_iff (site : C.site B.pos) (old : C.pending T B n a) :
    C.residual (C.walk T B n) (C.stash T B n a) q ↔
      (C.walk T B n).pos<q ∧ C.jump (C.walk T B a) q := by
  have late : C.residual (C.walk T B n) (C.stash T B n a) q →
      (C.walk T B n).pos<q :=
    fun res => (ok.residue (ok.walk_site T site n) res).2.1
  unfold residual jump at *
  rw [C.offset_reference T old,C.after_index T,C.after_index T] at ⊢
  rw [C.offset_reference T old,C.after_index T] at late
  constructor
  · intro yes
    refine ⟨late yes,old.1.2.2.1,yes.1,?_⟩
    intro b after early
    rcases Nat.lt_trichotomy b n with h|rfl|h
    · exact old.1.2.2.2 _ after h
    · exact yes.2.1
    exact yes.2.2 _ h early
  rintro ⟨early,_,aim,forecast⟩
  have := old.1.1
  exact ⟨aim,forecast n this early,fun b after lo => forecast b (by omega) lo⟩

theorem literal (honest : C.Honest z) (laws : C.Laws T)
    (site : C.site a) (dest : C.site b) (lt : a<b) (before : a<z) :
    C.cargo T a b=C.product a b := by
  unfold cargo
  have ord := (ok.tick a site).1
  have early : a≤C.endAt a := by unfold endAt; omega
  rw [honest _ site before]
  exact (laws _ _ _ early (ok.after site dest lt)).symm

theorem scalar (site : C.site B.pos) (honest : C.Honest z) (laws : C.Laws T)
    (lt : a<n) (endBound : (C.walk T B n).pos≤z) :
    (C.walk T B n).x=
      T.act (C.walk T B a).x (C.product (C.walk T B a).pos (C.walk T B n).pos) := by
  induction n with
  | zero => omega
  | succ n ih =>
    have before := ok.walk_strict T site (show n<n+1 by omega)
    have trueProd := ok.literal honest laws (ok.walk_site T site n)
      (ok.walk_site T site (n+1)) before (by omega)
    change T.act (C.walk T B n).x
      (C.cargo T (C.walk T B n).pos (C.walk T B (n+1)).pos)=_
    rw [trueProd]
    rcases Nat.lt_or_eq_of_le (show a≤n by omega) with l|rfl
    · rw [ih l (by omega),T.action,
        ←laws _ _ _ (ok.walk_order T site (Nat.le_of_lt l)) (Nat.le_of_lt before)]
    rfl

theorem settle_eq (site : C.site B.pos) (honest : C.Honest z) (laws : C.Laws T)
    (lt : a<n) (bound : (C.walk T B n).pos<z)
    (endSite : C.site q) (after : (C.walk T B n).pos<q) :
    C.settle T (C.walk T B n) (C.stash T B n a) q=C.pay T (C.walk T B a) q := by
  let j := C.walk T B n
  let p := C.walk T B a
  have old : C.site p.pos := ok.walk_site T site a
  have now : C.site j.pos := ok.walk_site T site n
  have early : p.pos<j.pos := ok.walk_strict T site lt
  change j.pos<z at bound
  change j.pos<q at after
  have scalar : j.x=T.act p.x (C.product p.pos j.pos) :=
    ok.scalar site honest laws lt (Nat.le_of_lt bound)
  have current := ok.literal honest laws now endSite after bound
  have previous := ok.literal honest laws old endSite (by omega) (by omega)
  refine Probe.ext rfl rfl ?_
  change T.plus (T.act j.x (C.cargo T j.pos q))
      ((C.signal p.pos).beta (T.mul (C.product (C.endAt p.pos) j.pos) (C.cargo T j.pos q)))=
    T.plus (T.act p.x (C.cargo T p.pos q))
      ((C.signal p.pos).beta (C.product (C.endAt p.pos) q))
  rw [current,previous,scalar,T.action,
    ←laws _ _ _ (Nat.le_of_lt early) (Nat.le_of_lt after),
    ←laws _ _ _ (ok.after old now early) (Nat.le_of_lt after)]

theorem collect_iff (site : C.site B.pos) (honest : C.Honest z) (laws : C.Laws T)
    (bound : (C.walk T B n).pos<z)
    (safe : ¬C.rejected T B n) (record : C.report T B n past) :
    C.collect T (C.walk T B n) past U ↔
      ∃ a q, a<n ∧ (C.walk T B n).pos<q ∧ C.jump (C.walk T B a) q ∧
        U=C.pay T (C.walk T B a) q := by
  constructor
  · rintro ⟨r,q,eq,res,rfl⟩
    rcases record with ⟨none,_⟩|⟨a,old,hit⟩
    · simp [none] at eq
    have same : r=C.stash T B n a := Option.some.inj (eq.symm.trans hit)
    subst r
    obtain ⟨early,yes⟩ := (ok.residual_iff site old).mp res
    exact ⟨a,q,old.1.1,early,yes,
      ok.settle_eq site honest laws old.1.1 bound (ok.jumping (ok.walk_site T site _) yes).1 early⟩
  rintro ⟨a,q,lt,early,hit,rfl⟩
  have old := ok.crossing_pending site safe lt early hit
  have exactPay := ok.settle_eq site honest laws lt bound
    (ok.jumping (ok.walk_site T site _) hit).1 early
  exact ⟨_,q,C.present T record old,(ok.residual_iff site old).mpr ⟨early,hit⟩,exactPay.symm⟩

theorem resolution (site : C.site S.pos) (honest : C.Honest z) (laws : C.Laws T)
    (h : C.Track T S B n) (bound : (C.walk T B n).pos<z)
    (safe : ¬C.rejected T B n) (record : C.report T B n past)
    (after : (C.walk T B n).pos<Q.pos) :
    C.resolve T (C.walk T B n) past Q ↔ C.Reach T S Q := by
  have orig := ok.base site h.start
  by_cases old : ∃ q, C.crossing T B n q
  · obtain ⟨q,a,lt,early,hit⟩ := old
    have yes := (ok.collect_iff (U:=C.pay T (C.walk T B a) q) orig honest laws
      bound safe record).mpr ⟨a,q,lt,early,hit,rfl⟩
    rw [C.did_collect T yes,ok.across site h lt hit after]
  have no : ∀ U, ¬C.collect T (C.walk T B n) past U := by
    intro U hx
    obtain ⟨a,q,lt,early,hit,_⟩ := (ok.collect_iff orig honest laws bound safe record).mp hx
    exact old ⟨q,a,lt,early,hit⟩
  rw [C.no_collect T no,ok.onward site h (fun q e => old ⟨q,e⟩) (Nat.le_of_lt after)]
end Valid
end
end GSH.Avoider.Chart
