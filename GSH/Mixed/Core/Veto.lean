module

public import GSH.Mixed.Core.Orders
public import GSH.Mixed.Core.Count

@[expose] public section

/-!
Survival charges and the physical veto in §22.4. Indices are actual
visit counts; the issue at a visit is after the incoming payment.
The charge of a hit is at the instant before this payment, when the
incoming episode is still the current one. No field lies between the
horizon t−η used for survival and the future true hit.
-/
set_option autoImplicit false

namespace GSH.Control

structure Scales where
  K : Nat   -- K_s
  a : Nat   -- a_0
  c : Nat   -- c_ref
  lag : Nat -- η
  lag_pos : 0 < lag
  slack : 1000*(lag+a+c+20) ≤ K
  overlap : c+20 ≤ a

/-- An issue refers to its own occurrence, not to a possibly repeated
immutable packet. E e is the uninterrupted trajectory of episode e.
On the actual prefix up through the income at t, its block numbers
agree with the integer t-axis here. -/
structure Book (I : Type) where
  E : Nat → Episode I
  pre : Nat → Nat
  ref : Nat → I → Nat
  limit : Scales

namespace Book
variable {I : Type} (B : Book I)

structure Charge (e : Nat) (i : I) (t : Nat) : Prop where
  actual : B.pre t = e
  current : ∀ u, (B.E e).start i < u → u ≤ t → B.pre u = e
  early : (B.E e).start i + B.limit.K ≤ t + B.limit.a + 2
  ahead : B.ref e i ≤ t + B.limit.a
  behind : t ≤ B.ref e i + B.limit.c + 2
  survival : (B.E e).Survives i (t-B.limit.lag)

theorem overlap {e f : Nat} {i j : I} {u v : Nat}
    (a : B.Charge e i u) (b : B.Charge f j v) (order : u ≤ v)
    (close : 3*(v-u) ≤ B.limit.K) : e=f ∧ i=j := by
  have spare := B.limit.slack
  have early := a.early
  have early' := b.early
  have old : (B.E f).start j < u-B.limit.lag := by omega
  have same := (a.actual.symm.trans (b.current u (by omega) order))
  subst f
  exact ⟨rfl,(B.E e).one_survivor a.survival b.survival (by omega) old⟩

theorem diameter {e f : Nat} {i j : I} {u v : Nat}
    (a : B.Charge e i u) (b : B.Charge f j v) (order : u ≤ v)
    (close : 3*(v-u) ≤ B.limit.K) :
    v ≤ u+B.limit.a+B.limit.c+2 := by
  obtain ⟨rfl,rfl⟩ := B.overlap a b order close
  have := a.ahead
  have := b.behind
  omega



/-- An incoming general hit in the uninterrupted episode. The actual
hit visit is either the expected block or a shortening inside that
block. The reserve is measured to the reference. -/
structure Incoming (e : Nat) (i : I) (t : Nat) : Prop where
  paid : (B.E e).Wins i
  ordinary : (B.E e).terminal i = false
  general : (B.E e).general i
  reserve : (B.E e).start i + B.limit.K ≤ B.ref e i
  refHit : B.ref e i ≤ (B.E e).hit i
  maxRef : (B.E e).hit i ≤ B.ref e i + B.limit.c
  same : (B.E e).hit i ≤ t
  short : t ≤ (B.E e).hit i + 1
  current : ∀ u, (B.E e).start i < u → u ≤ t → B.pre u = e

def Lost (t : Nat) : Prop :=
  ∃ e i u, B.Charge e i u ∧ u ≤ t ∧ t ≤ u+B.limit.a

theorem survival_at {e : Nat} {i : I} (pay : (B.E e).Wins i)
    (ord : (B.E e).terminal i = false) {cut : Nat}
    (early : cut ≤ (B.E e).hit i) : (B.E e).Survives i cut := by
  refine ⟨pay.toAllowed,ord,?_⟩
  intro j completed guessed far
  have earlier : (B.E e).start j < (B.E e).hit i := by omega
  have beforeHit : (B.E e).beginAt j < (B.E e).hits i := by
    by_cases ok : (B.E e).beginAt j < (B.E e).hits i
    · exact ok
    have late : (B.E e).hit i ≤ (B.E e).start j :=
      (B.E e).monotone (Nat.le_of_not_gt ok)
    omega
  apply pay.tests j completed beforeHit far
  rintro ⟨_,term|⟨_,eq⟩⟩
  · rw [ord] at term; contradiction
  · omega

/-- A first general hit within the protected forward neighbourhood
charges the previous candidate. No assertion about failures after
the survival cutoff at this candidate is used. -/
theorem protect {e t p : Nat} {i : I} (a : B.Incoming e i t)
    (past : p ≤ t) (close : t ≤ p + B.limit.a) : B.Charge e i p := by
  have k := B.limit.slack
  have lag := B.limit.lag_pos
  have start := a.reserve
  have ref := a.refHit
  have maxRef := a.maxRef
  have hit := a.same
  have gap := a.short
  refine ⟨a.current p (by omega) past,?_,by omega,by omega,by omega,
    B.survival_at a.paid a.ordinary (by omega)⟩
  exact fun u old newer => a.current u old (by omega)

theorem veto_neighbour {e t p : Nat} {i : I} (a : B.Incoming e i t)
    (left : p ≤ t + B.limit.a) (right : t ≤ p + B.limit.a) :
    B.Lost p := by
  by_cases o : p ≤ t
  · exact ⟨e,i,p,B.protect a o right,by omega,by omega⟩
  · exact ⟨e,i,t,B.protect a (by omega) (by omega),by omega,left⟩

/-- A real target at the proposed high's current block cannot pay
first. Only pre-payment data up to the proposed visit are needed.
In an episode starting by a payment at the proposal, no old request
can be so mature anyway. -/
theorem physical {e : Nat} {i : I} (pay : (B.E e).Wins i)
    (unvetoed : ¬B.Lost ((B.E e).start i))
    (episode : ∀ j u, (B.E e).start j < u → u ≤ (B.E e).start i → B.pre u = e)
    (control : ∀ j, (B.E e).Wins j → (B.E e).general j →
      (B.E e).terminal j = false ∧ (B.E e).start j+B.limit.K ≤ B.ref e j ∧
      B.ref e j ≤ (B.E e).hit j ∧ (B.E e).hit j ≤ B.ref e j+B.limit.c)
    (pending : ∀ j, (B.E e).Wins j → (B.E e).hits j ≤ (B.E e).hits i →
      (B.E e).beginAt i < (B.E e).hits j) : (B.E e).firstPay i := by
  apply (B.E e).forced pay _ pending
  intro _ j wins _ general hit
  obtain ⟨ord,delay,arr,latest⟩ := control j wins general
  have record : B.Incoming e j ((B.E e).start i) :=
    ⟨wins,ord,general,delay,arr,latest,by omega,by omega,episode j⟩
  exact unvetoed (B.veto_neighbour record (by omega) (by omega))

/-- Use distinct episode names when a payment opens a new episode.
The gap bound comes before any counting or assumptions on cost. -/
theorem payment_gap {e f t u : Nat} {i j : I}
    (a : B.Incoming e i t) (b : B.Incoming f j u)
    (order : t < u) (change : e ≠ f) : t + B.limit.K ≤ u := by
  have slack := B.limit.slack
  have started := a.reserve
  have ref := a.refHit
  have elapsed := a.same
  have payeq := a.current t (by omega) (by omega)
  have later := b.reserve
  have hit := b.refHit
  have now := b.same
  by_cases late : (B.E f).start j < t
  · exact False.elim (change (payeq.symm.trans (b.current _ late (by omega))))
  omega

def width (s : Scales) := (s.K+3)/4

/-- A stronger estimate than (22.1), allowing each survival charge
its own forward extension whether or not it paid. -/
theorem thin {x y : Nat} (u : B.Lost x) (v : B.Lost y)
    (_order : x ≤ y) (nearby : y < x + width B.limit) :
    y ≤ x + (2*B.limit.a + B.limit.c + 2) := by
  obtain ⟨e,i,t,ct,tx,xt⟩ := u
  obtain ⟨f,j,z,cz,zy,yz⟩ := v
  have spare := B.limit.slack
  unfold width at nearby
  by_cases o : t ≤ z
  · have d := B.diameter ct cz o (by omega)
    omega
  omega

open GSH.Counter

theorem loss_bound (a n : Nat) :
    width B.limit * cnt B.Lost a n ≤
    (width B.limit+n) * (2*B.limit.a+B.limit.c+3) := by
  have spare := B.limit.slack
  apply chunks (by unfold width; omega)
  intro b m _ _ small
  apply cnt_diameter (D:=2*B.limit.a+B.limit.c+2)
  intro x y l o r p q
  exact B.thin p q o (by omega)

set_option maxHeartbeats 2000000 in
theorem veto_sparse (a n : Nat) (long : width B.limit ≤ n) :
    50 * cnt B.Lost a n ≤ n := by
  have spare := B.limit.slack
  have mul : (2*B.limit.a+B.limit.c+3)*100 ≤ width B.limit := by
    unfold width
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 4)).2
    omega
  have pos : 0 < width B.limit := by omega
  apply Nat.le_of_mul_le_mul_left _ pos
  calc
    _ = width B.limit * cnt B.Lost a n * 50 := by
        rw [Nat.mul_assoc,Nat.mul_comm (cnt _ _ _) 50]
    _ ≤ ((width B.limit+n)*(2*B.limit.a+B.limit.c+3))*50 :=
        Nat.mul_le_mul_right _ (B.loss_bound a n)
    _ ≤ ((n+n)*(2*B.limit.a+B.limit.c+3))*50 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.add_le_add_right long n))
    _ = n * ((2*B.limit.a+B.limit.c+3)*100) := by
        rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc n _ 50,
          show 100 = 50+50 from rfl, Nat.mul_add _ 50 50, Nat.mul_add n]
    _ ≤ n * width B.limit := Nat.mul_le_mul_left _ mul
    _ = _ := Nat.mul_comm _ _

end Book
end GSH.Control
