module

public import GSH.Mixed.Core.Packing
public import GSH.Mixed.Core.Veto
public import GSH.Mixed.Core.Band

@[expose] public section

/-!
Physical opportunity in a reverse band, Sections 20.6, 22.4, 24.3.
The hypotheses on each lost mathematical visit supply just one
witness with the real §19.4 comparisons outside a list of twenty
possible omissions. The arithmetic obstruction-to-witness argument,
the correspondence with the controller and the existence of the
protected strip are external to this result.
-/
set_option autoImplicit false

namespace GSH.Opportunity
open GSH.Counter GSH.Recall GSH.Control

def radius (k : Nat) := 10000*(k+10)+3000
def diameter (k : Nat) := 2*radius k/5+1
def m0 (k : Nat) := 100000000000000*((k+10)*(k+10))
def width (k : Nat) := m0 k / 10

theorem margins (k : Nat) : 0 < width k ∧
    (3*41*(diameter k+1))*100 ≤ width k := by
  have square := Nat.mul_le_mul_left (k+10) (show 1 ≤ k+10 by omega)
  rw [Nat.mul_one] at square
  unfold width m0 diameter radius
  omega

variable {A : Line} {δ g : Nat} {I : Type} (B : Book I) (P : Path A)

/-- Only general arrivals in the protected strip need an incoming
payment of the controller. Different payments give different names
to the episodes they terminate. -/
structure Linked (a n : Nat) : Prop where
  paid : ∀ j, a ≤ j → j < a+n → P.general j → ∃ e i, B.Incoming e i j
  epoch : ∀ i j, a ≤ i → i < j → j < a+n →
    P.general i → P.general j → B.pre i ≠ B.pre j

variable {B P}

theorem Linked.gap {a n i j : Nat} (link : Linked B P a n)
    (l : a ≤ i) (o : i < j) (r : j < a+n)
    (x : P.general i) (y : P.general j) : i + B.limit.K ≤ j := by
  obtain ⟨e,v,pi⟩ := link.paid i l (by omega) x
  obtain ⟨f,w,pj⟩ := link.paid j (by omega) r y
  have diff := link.epoch i j l o r x y
  rw [(B.protect pi (p:=i) (by omega) (by omega)).actual,
    (B.protect pj (p:=j) (by omega) (by omega)).actual] at diff
  exact B.payment_gap pi pj o diff

theorem ordinary_bounds (h : A.Measured δ g) {i j : Nat} (span : P.Span i j) :
    P.cost δ i + 5*((j-i)*δ) ≤ P.cost δ j := by
  have start := P.atSite i (Nat.le_trans span.order span.inside)
  have live := P.live j span.inside
  rw [span.finish] at live
  have := h.interval_low start live
  rw [← span.finish] at this
  exact this

/-- With at most one short step, the cost is at least that of j-i-1
ordinary steps. The conclusion includes either endpoint. -/
theorem actual_bounds (h : A.Measured δ g) {i j : Nat}
    (order : i ≤ j) (live : j ≤ P.last)
    (one : ∀ u v, i < u → u < v → v ≤ j → P.general u → P.general v → False) :
    P.cost δ i + 5*((j-i)*δ) ≤ P.cost δ j + 5*δ := by
  by_cases short : ∃ z, i < z ∧ z ≤ j ∧ P.general z
  · obtain ⟨z,l,r,s⟩ := short
    have before : P.Span i (z-1) := by
      refine ⟨by omega,by omega,?_⟩
      intro u x y
      cases e : P.general u with
      | false => rfl
      | true => exact False.elim (one u z x (by omega) r e s)
    have after : P.Span z j := by
      refine ⟨r,live,?_⟩
      intro v x y
      cases e : P.general v with
      | false => rfl
      | true => exact False.elim (one z v l x y s e)
    have := ordinary_bounds h before
    have := ordinary_bounds h after
    have := P.monotone δ (show z-1 ≤ z by omega) (by omega)
    rw [show j-i=(z-1-i)+(j-z)+1 by omega,
      Nat.succ_mul ((z-1-i)+(j-z)) δ,Nat.add_mul]
    omega
  have span : P.Span i j := by
    refine ⟨order,live,?_⟩
    intro u l r
    cases e : P.general u with
    | false => rfl
    | true => exact False.elim (short ⟨u,l,r,e⟩)
  have := ordinary_bounds h span
  omega

/-- Each obstruction-to-agreement witness is close to a real incident
position. The number pos need not itself be a site. -/
structure Located (P : Path A) (δ k a n : Nat) (E : Evidence) : Prop where
  checks : E.Checks 20 a n
  near : ∃ pos : Nat → Nat, ∀ i, a ≤ i → i < a+n → E.active i →
    P.cost δ i ≤ pos (E.item i)+radius k*δ ∧
    pos (E.item i) ≤ P.cost δ i+radius k*δ

theorem item_cost (h : A.Measured δ g) {k a n : Nat} {E : Evidence}
    (ok : Located P δ k a n E) (link : Linked B P a n)
    (live : a+n ≤ P.last+1) (short : n ≤ B.limit.K) :
    cnt E.active a n ≤ 41*(diameter k+1) := by
  obtain ⟨pos,near⟩ := ok.near
  apply E.packing ok.checks (D:=diameter k)
  intro i j l o r x y same
  have one : ∀ u v, i < u → u < v → v ≤ j → P.general u → P.general v → False := by
    intro u v first d last hu hv
    have := link.gap (by omega) d (by omega) hu hv
    omega
  have lo := actual_bounds h o (by omega) one
  have early := (near i l (by omega) x).2
  have late := (near j (by omega) r y).1
  rw [same] at early
  have compar : 5*(j-i)*δ ≤ (2*radius k+5)*δ := by
    rw [Nat.add_mul, Nat.mul_assoc 2, Nat.mul_assoc 5]
    omega
  have := Nat.le_of_mul_le_mul_right compar h.pos
  unfold diameter
  omega

/-- The evidence can depend on the block chosen. The three active
subsets can overlap, and their item labellings need not be related. -/
def Local (P : Path A) (δ k a n : Nat) (bad : Nat → Prop) : Prop :=
  ∃ u v pair : Evidence,
  Located P δ k a n u ∧ Located P δ k a n v ∧ Located P δ k a n pair ∧
  ∀ t, a ≤ t → t < a+n → bad t → u.active t ∨ v.active t ∨ pair.active t

theorem packing_three (h : A.Measured δ g) {k a n : Nat} {bad : Nat → Prop}
    (ok : Local P δ k a n bad) (link : Linked B P a n) (live : a+n ≤ P.last+1)
    (short : n ≤ B.limit.K) :
    cnt bad a n ≤ 3*41*(diameter k+1) := by
  obtain ⟨u,v,p,x,y,z,cover⟩ := ok
  have := item_cost h x link live short
  have := item_cost h y link live short
  have := item_cost h z link live short
  have := cnt_union (P:=bad) (Q:=u.active) (R:=fun i => v.active i ∨ p.active i) cover
  have := cnt_union (a:=a) (n:=n) (P:=fun i => v.active i ∨ p.active i)
    (Q:=v.active) (R:=p.active) (fun _ _ _ w => w)
  omega

theorem near_sparse (h : A.Measured δ g) {k a n : Nat} {bad : Nat → Prop}
    (ok : ∀ b m, a ≤ b → b+m ≤ a+n → m ≤ width k → Local P δ k b m bad)
    (link : Linked B P a n) (live : a+n ≤ P.last+1)
    (ample : width k ≤ n) (timing : width k ≤ B.limit.K) :
    50*cnt bad a n ≤ n := by
  obtain ⟨pos,small⟩ := margins k
  have block : width k * cnt bad a n ≤ (width k+n)*(3*41*(diameter k+1)) := by
    apply chunks pos
    intro b m l r short
    have cut : Linked B P b m :=
      ⟨fun i u v => link.paid i (by omega) (by omega),
        fun i j u o v => link.epoch i j (by omega) o (by omega)⟩
    exact packing_three h (ok b m l r short) cut (by omega) (by omega)
  apply Nat.le_of_mul_le_mul_left _ pos
  let c := 3*41*(diameter k+1)
  calc
    _ = width k * cnt bad a n * 50 := by
        rw [Nat.mul_assoc,Nat.mul_comm (cnt _ _ _) 50]
    _ ≤ ((width k+n)*c)*50 := Nat.mul_le_mul_right _ block
    _ ≤ ((n+n)*c)*50 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.add_le_add_right ample n))
    _ = n * (c*100) := by
        rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc n c 50,
          show 100 = 50+50 from rfl, Nat.mul_add c 50 50, Nat.mul_add n]
    _ ≤ n * width k := Nat.mul_le_mul_left _ small
    _ = _ := Nat.mul_comm _ _

/-- Take a reverse band subinterval of exactly K_s visits. The input
requires evidence only for losses inside that band. There is no
restriction on the number of on-orbit payments. -/
theorem exists_sender (h : A.Measured δ g) {k H q : Nat} {bad : Nat → Prop}
    (live : q ≤ P.last) (room : P.cost δ 0 + 110*(H*δ) ≤ P.cost δ q)
    (timing : width k ≤ B.limit.K) (long : 100*B.limit.K ≤ 10*H)
    (guarded : ∀ a n, a+n ≤ q →
      (∀ i, a ≤ i → i < a+n → P.InBand δ H i q) → Linked B P a n)
    (evidence : ∀ a n, a+n ≤ q → n ≤ width k →
      (∀ i, a ≤ i → i < a+n → P.InBand δ H i q) → Local P δ k a n bad) :
    ∃ p, p < q ∧ P.InBand δ H p q ∧ ¬ B.Lost p ∧ ¬ bad p := by
  have stable := B.limit.slack
  obtain ⟨a,last,band⟩ := P.reverse h (w:=B.limit.K-1) live room (by omega)
  have ok : ∀ i, a ≤ i → i < a+B.limit.K → P.InBand δ H i q :=
    fun i l r => band i l (by omega)
  have localok : ∀ b m, a ≤ b → b+m ≤ a+B.limit.K → m ≤ width k → Local P δ k b m bad :=
    fun b m l r w => evidence b m (by omega) w (fun i x y => ok i (by omega) (by omega))
  have link := guarded a B.limit.K (by omega) ok
  have := near_sparse h localok link (by omega) timing timing
  have := B.veto_sparse a B.limit.K (by unfold Book.width; omega)
  obtain ⟨i,l,r,v,w⟩ := covered (P:=B.Lost) (Q:=bad) (a:=a) (n:=B.limit.K) (by omega)
  exact ⟨i,by omega,ok i l r,v,w⟩

end GSH.Opportunity
