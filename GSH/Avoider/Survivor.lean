module

public import GSH.Avoider.Expansion

@[expose] public section

/-!
A single earlier proposal survives up to, but excluding, the current
letter. Only a positive countdown is transmitted. The negative tail
below the four rejected countdowns can never cross the probe.
-/
set_option autoImplicit false
namespace GSH.Avoider
open scoped Classical
noncomputable section
variable {α M V : Type} {d : Scale}

def remembered (A : History) (past : Option (Prior M V)) :=
  ∀ r, past=some r → ∃ i, A i=r.W

namespace Chart
variable (C : Chart d M V) (T : Action α M V)
  {P S B Q : Probe V} {n m a b q z : Nat}

def survives (B : Probe V) (n a : Nat) :=
  a<n ∧ n≤a+119 ∧ C.gate (C.walk T B a) ∧
    ∀ b, a<b → b<n → (C.instruction (C.walk T B a)).W.has (C.instruction (C.walk T B b)).u

def due (B : Probe V) (a : Nat) :=
  a+(C.instruction (C.walk T B a)).packet.depth

def rejected (B : Probe V) (n : Nat) :=
  ∃ a, C.survives T B n a ∧ C.due T B a≤n ∧ n≤C.due T B a+3

def pending (B : Probe V) (n a : Nat) :=
  C.survives T B n a ∧ n<C.due T B a

def stash (B : Probe V) (n a : Nat) : Prior M V :=
  let p := (C.walk T B a).pos
  let j := (C.walk T B n).pos
  { remaining := ⟨min 108 (C.due T B a-n-1),by omega⟩
    packet := (C.signal p).cmd.packet
    W := (C.signal p).cmd.W
    b := fun t => (C.signal p).beta (T.mul (C.product (C.endAt p) j) t) }

def report (B : Probe V) (n : Nat) (past : Option (Prior M V)) :=
  (past=none ∧ ∀ a, ¬C.pending T B n a) ∨
    (∃ a, C.pending T B n a ∧ past=some (C.stash T B n a))

theorem report_exists (B : Probe V) (n : Nat) : ∃ past, C.report T B n past := by
  by_cases old : ∃ a, C.pending T B n a
  · obtain ⟨a,h⟩ := old
    exact ⟨_,Or.inr ⟨a,h,rfl⟩⟩
  exact ⟨_,Or.inl ⟨rfl,fun a h => old ⟨a,h⟩⟩⟩

theorem survives_unique (x : C.survives T B n a) (y : C.survives T B n b) :
    a=b := by
  rcases Nat.lt_trichotomy a b with lt|eq|gt
  · have := x.2.1
    have := y.1
    exact False.elim (C.excluded T B lt (by omega) (x.2.2.2 _ lt y.1) y.2.2.1)
  · exact eq
  have := y.2.1
  have := x.1
  exact False.elim (C.excluded T B gt (by omega) (y.2.2.2 _ gt x.1) x.2.2.1)

/-- If the earlier report reaches the second origin and the second
one reaches the first endpoint, their origins have to coincide. -/
theorem same_survivor (x : C.survives T B n a) (y : C.survives T B m b)
    (under : a<m) (other : b<n) : a=b := by
  rcases Nat.lt_trichotomy a b with lt|eq|gt
  · have := x.2.1
    exact False.elim (C.excluded T B lt (by omega) (x.2.2.2 _ lt other) y.2.2.1)
  · exact eq
  have := y.2.1
  exact False.elim (C.excluded T B gt (by omega) (y.2.2.2 _ gt under) x.2.2.1)

theorem countdown (old : C.pending T B n a) :
    n+((C.stash T B n a).remaining.val+1)=C.due T B a := by
  have := old.1.1
  have := old.2
  have size : C.due T B a≤a+108 :=
    Nat.add_le_add_left (C.instruction (C.walk T B a)).packet.bounds.2 a
  change n+(min 108 (C.due T B a-n-1)+1)=_
  omega

theorem present {past : Option (Prior M V)} (r : C.report T B n past)
    (h : C.pending T B n a) : past=some (C.stash T B n a) := by
  rcases r with ⟨_,none⟩|⟨i,k,hit⟩
  · exact False.elim (none _ h)
  rw [←C.survives_unique T k.1 h.1]
  exact hit

theorem retained {past : Option (Prior M V)} (r : C.report T B n past) :
    remembered (C.walk T B n).seen past := by
  intro y eq
  rcases r with ⟨none,_⟩|⟨i,k,hit⟩
  · simp [none] at eq
  have same : y=C.stash T B n i := Option.some.inj (eq.symm.trans hit)
  rw [same]
  exact C.stored T B k.1.1 (by have := k.1.2.1; omega)

def residual (J : Probe V) (r : Prior M V) (q : Nat) :=
  C.located (C.orbit J.pos (r.remaining.val+1)) r.packet.rank q ∧
    r.W.has (C.instruction J).u ∧ C.covered (C.theta J.pos) (C.bit J.pos) r.W q

def settle (J : Probe V) (r : Prior M V) (q : Nat) : Probe V :=
  ⟨q,r.packet.give,T.plus (C.send T J q) (r.b (C.cargo T J.pos q))⟩

def collect (J : Probe V) (past : Option (Prior M V)) (Q : Probe V) :=
  ∃ r q, past=some r ∧ C.residual J r q ∧ Q=C.settle T J r q

def resolve (J : Probe V) (past : Option (Prior M V)) (Q : Probe V) :=
  ((∀ U, ¬C.collect T J past U) ∧ C.Reach T J Q) ∨
  (∃ U, C.collect T J past U ∧ C.Reach T U Q)

theorem no_residual {past : Option (Prior M V)} (gate : C.gate P)
    (old : remembered P.seen past) : ∀ U, ¬C.collect T P past U := by
  rintro _ ⟨r,q,here,h,_⟩
  obtain ⟨i,eq⟩ := old _ here
  exact gate i (by rw [eq]; exact h.2.1)

theorem collect_unique {past : Option (Prior M V)} {U : Probe V}
    (h : C.collect T P past U) (k : C.collect T P past Q) : U=Q := by
  obtain ⟨r,q,hit,u,rfl⟩ := h
  obtain ⟨s,z,h',v,rfl⟩ := k
  have same : r=s := Option.some.inj (hit.symm.trans h')
  subst s
  rw [C.located_unique u.1 v.1]

theorem did_collect {past : Option (Prior M V)} {U : Probe V}
    (h : C.collect T P past U) :
    C.resolve T P past Q ↔ C.Reach T U Q := by
  constructor
  · rintro (⟨no,_⟩|⟨F,f,run⟩)
    · exact False.elim (no _ h)
    rwa [C.collect_unique T h f]
  exact fun run => Or.inr ⟨_,h,run⟩

theorem no_collect {past : Option (Prior M V)} (h : ∀ U, ¬C.collect T P past U) :
    C.resolve T P past Q ↔ C.Reach T P Q := by
  constructor
  · rintro (⟨_,run⟩|⟨F,f,_⟩)
    · exact run
    exact False.elim (h _ f)
  exact fun run => Or.inl ⟨h,run⟩

namespace Valid
variable {C T} (ok : C.Valid)
include ok

theorem residue (site : C.site P.pos) {r : Prior M V} (res : C.residual P r q) :
    C.site q ∧ P.pos<q ∧ q<P.pos+d.L/10 := by
  have pt := ok.point site (r.remaining.val+1)
  have ord := ok.progresses site (r.remaining.val+1)
  obtain ⟨target,after,_,max⟩ := ok.target pt res.1.1
  have := (ok.ranged site (n:=r.remaining.val+1)
    (Nat.zero_le _) (show _≤109 by omega)).2
  have := d.scale
  have := show d.G=1000000*d.R from rfl
  exact ⟨target,by omega,ok.close (by omega)⟩

theorem crossing_survives (site : C.site B.pos) (lt : a<n)
    (early : (C.walk T B n).pos<q) (hit : C.jump (C.walk T B a) q) :
    C.survives T B n a := by
  have := ok.within T site hit (Nat.le_of_lt lt) early
  refine ⟨lt,by omega,hit.1,?_⟩
  intro b l h
  exact C.through T B hit l (Nat.lt_trans (ok.walk_strict T site h) early)

theorem overdue (site : C.site B.pos) (hit : C.jump (C.walk T B a) q)
    (late : C.due T B a+4≤n) : q<(C.walk T B n).pos := by
  have loc := (C.aim_at (p:=(C.walk T B a).pos)
    (r:=(C.instruction (C.walk T B a)).packet) rfl).mp hit.2.1
  rw [←C.walk_pos T,←C.walk_add] at loc
  change C.located (C.walk T B (C.due T B a)).pos _ q at loc
  have := (ok.target (ok.walk_site T site _) loc.1).2.2.2
  have room := (ok.summed (ok.walk_site T site (C.due T B a)) 4).1
  rw [←C.walk_pos T,←C.walk_add] at room
  have := C.monotone (ok.walk_order T site late)
  have := d.source
  have := show d.G=1000000*d.R from rfl
  apply Nat.lt_of_not_le
  intro wrong
  have := C.monotone wrong
  omega

theorem crossing_pending (site : C.site B.pos) (safe : ¬C.rejected T B n)
    (lt : a<n) (early : (C.walk T B n).pos<q) (hit : C.jump (C.walk T B a) q) :
    C.pending T B n a := by
  have live := ok.crossing_survives site lt early hit
  refine ⟨live,?_⟩
  apply Nat.lt_of_not_le
  intro late
  have : ¬(C.due T B a+4≤n) := fun old =>
    Nat.lt_asymm early (ok.overdue site hit old)
  exact safe ⟨a,live,late,by omega⟩
end Valid
end Chart
end
end GSH.Avoider
