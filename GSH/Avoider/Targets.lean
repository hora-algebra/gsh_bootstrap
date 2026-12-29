module

public import GSH.Avoider.Default

@[expose] public section

/-!
Choosing a packet. The rank is zero-based. All naming tests below
are formulas with a proposed endpoint q, with no search for proof
of absence of a target.
-/
set_option autoImplicit false
namespace GSH.Avoider
open scoped Classical
noncomputable section
variable {d : Scale} {M V : Type}

def Packet.depth (r : Packet) := 99+r.index.val
theorem Packet.bounds (r : Packet) : 99≤r.depth ∧ r.depth≤108 := by
  unfold depth
  omega

def Forecast.has (W : Forecast) (u : Color) := ∃ i, W i=some u

namespace Chart
variable (C : Chart d M V) {θ x y p q n a b f : Nat} {e : Bool} {r : Packet}

def orbit (p : Nat) : Nat → Nat
  | 0 => p
  | n+1 => C.next (orbit p n)

theorem orbit_add (p a b : Nat) :
    C.orbit p (a+b)=C.orbit (C.orbit p a) b := by
  induction b with
  | zero => rfl
  | succ b ih => rw [←Nat.add_assoc,orbit,ih]; rfl

def advance (θ : Nat) (e : Bool) (n : Nat) := C.orbit (C.cross θ e) n

theorem move (p n : Nat) :
    C.advance (C.theta p) (C.bit p) n=C.orbit p (n+1) := by
  rw [show n+1=1+n by omega,C.orbit_add]
  rfl

def eligible (f q : Nat) :=
  C.site q ∧ d.G/2≤C.dist (C.theta f) q ∧ C.dist (C.theta f) q≤3*d.G

def located (f : Nat) (k : Rank) (q : Nat) :=
  C.eligible f q ∧ count (C.eligible f) 0 q=k.val

def aim (θ : Nat) (r : Packet) (q : Nat) :=
  C.located (C.advance θ r.bit (r.depth-1)) r.rank q

def covered (θ : Nat) (e : Bool) (W : Forecast) (q : Nat) :=
  ∀ n, C.advance θ e n<q → W.has (C.signal (C.advance θ e n)).cmd.u

def predict (θ : Nat) (e : Bool) : Forecast :=
  fun i => some (C.signal (C.advance θ e i.val)).cmd.u

theorem aim_at (eq : r.bit=C.bit p) :
    C.aim (C.theta p) r q ↔ C.located (C.orbit p r.depth) r.rank q := by
  rw [aim,eq,C.move,show r.depth-1+1=r.depth by have := r.bounds; omega]

theorem covered_at {W : Forecast} :
    C.covered (C.theta p) (C.bit p) W q ↔
    ∀ n, 0<n → C.orbit p n<q → W.has (C.signal (C.orbit p n)).cmd.u := by
  constructor
  · rintro old (_|n) pos
    · omega
    rw [←C.move]
    exact old _
  · intro all n
    rw [C.move]
    exact all _ (by omega)

theorem located_unique {k : Rank} (left : C.located f k x)
    (right : C.located f k y) : x=y :=
  count.eq_of_rank left.1 right.1 (left.2.trans right.2.symm)

theorem aim_unique (left : C.aim θ r x) (right : C.aim θ r y) : x=y :=
  C.located_unique left right

namespace Valid
variable {C} (ok : C.Valid)
include ok

theorem point (site : C.site p) (n : Nat) : C.site (C.orbit p n) := by
  induction n with
  | zero => exact site
  | succ n ih => exact (ok.forward ih).1

theorem progresses (site : C.site p) (n : Nat) : p+n≤C.orbit p n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    have := ok.progress (ok.point site n)
    rw [orbit]
    omega

theorem ordered (site : C.site p) (h : a≤b) : C.orbit p a≤C.orbit p b := by
  have := ok.progresses (ok.point site a) (b-a)
  rw [←C.orbit_add,Nat.add_sub_of_le h] at this
  omega

theorem strict (site : C.site p) (h : a<b) : C.orbit p a<C.orbit p b :=
  Nat.lt_of_lt_of_le (ok.progress (ok.point site a)) (ok.ordered site (show a+1≤b from h))

theorem summed (site : C.site p) (n : Nat) :
    C.cost p+n*(d.G-2*d.R)≤C.cost (C.orbit p n) ∧
    C.cost (C.orbit p n)≤C.cost p+n*(d.G+7*d.R) := by
  induction n with
  | zero => simp [orbit]
  | succ n ih =>
    have := (ok.forward (ok.point site n)).2.2
    rw [orbit,Nat.succ_mul n,Nat.succ_mul n]
    omega

theorem ranged (site : C.site p) (lo : a≤n) (hi : n≤b) :
    C.cost p+a*(d.G-2*d.R)≤C.cost (C.orbit p n) ∧
    C.cost (C.orbit p n)≤C.cost p+b*(d.G+7*d.R) := by
  have := ok.summed site n
  have := Nat.mul_le_mul_right (d.G-2*d.R) lo
  have := Nat.mul_le_mul_right (d.G+7*d.R) hi
  omega

theorem advanced (lo : p≤θ) (hi : θ≤p+2*d.H) (e : Bool) (n : Nat) :
    C.site (C.advance θ e n) ∧
    C.cost p+(n+1)*(d.G-2*d.R)≤C.cost (C.advance θ e n) ∧
    C.cost (C.advance θ e n)≤C.cost p+(n+1)*(d.G+7*d.R) := by
  have step := ok.motion θ e lo hi
  have := ok.summed step.1 n
  refine ⟨ok.point step.1 _,?_⟩
  rw [Nat.succ_mul n,Nat.succ_mul n]
  unfold advance
  omega

theorem target (site : C.site f) (elig : C.eligible f q) :
    C.site q ∧ f+d.G/2≤q ∧ C.cost f+d.G/2≤C.cost q+2*d.R ∧
      C.cost q≤C.cost f+3*d.G+2*d.R := by
  obtain ⟨pt,lo,hi⟩ := elig
  have := C.short (C.theta f) q
  have := (ok.tick f site).1
  have G : 2<d.G := by have := d.source; unfold Scale.G; omega
  have := ok.comparison site (show f≤q by omega)
  exact ⟨pt,by omega,by omega,by omega⟩

theorem rank (site : C.site f) (elig : C.eligible f q) :
    ∃ k, C.located f k q := by
  have small : count (C.eligible f) 0 q<4000000000000 := by
    by_cases yes : count (C.eligible f) 0 q<4000000000000
    · exact yes
    have start : ∀ i, 0≤i → i<q → C.eligible f i → C.cost f≤C.cost i := by
      intro i _ _ lit
      exact C.monotone (by have := (ok.target site lit).2.1; omega)
    have apart : ∀ i j, 0≤i → i<j → j<q → C.eligible f i → C.eligible f j →
        C.cost i+d.g≤C.cost j :=
      fun _ _ _ order _ x y => ok.gap x.1 y.1 order
    obtain ⟨i,_,_,el,above⟩ :=
      count.room (n:=3999999999999) (by omega) start apart
    have high := (ok.target site el).2.2.2
    have := d.g_pos
    unfold Scale.G Scale.R at high
    omega
  exact ⟨⟨_,small⟩,elig,rfl⟩

theorem aimed (lo : p≤θ) (hi : θ≤p+2*d.H) (h : C.aim θ r q) :
    C.site q ∧ C.cost p+99*d.G<C.cost q ∧ C.cost q<C.cost p+112*d.G ∧
      p+d.G≤q ∧ q<p+d.L/10 := by
  have := r.bounds
  obtain ⟨site,l,u⟩ := ok.advanced lo hi r.bit (r.depth-1)
  rw [show r.depth-1+1=r.depth by omega] at l u
  obtain ⟨t,after,lit,cap⟩ := ok.target site h.1
  have := Nat.mul_le_mul_right (d.G-2*d.R) this.1
  have := Nat.mul_le_mul_right (d.G+7*d.R) r.bounds.2
  have := d.source
  have := show d.G=1000000*d.R from rfl
  have early := ok.progresses (ok.crossing θ r.bit).1 (r.depth-1)
  have := C.above (ok.crossing θ r.bit)
  change C.cross θ r.bit+(r.depth-1)≤C.advance θ r.bit (r.depth-1) at early
  exact ⟨t,by omega,by omega,by omega,ok.close (by omega)⟩

theorem few (site : C.site p) (early : C.orbit p n<q)
    (cap : C.cost q≤C.cost p+112*d.G) : n<113 := by
  apply Nat.lt_of_not_le
  intro bad
  have := (ok.ranged site bad (Nat.le_refl n)).1
  have := C.monotone (Nat.le_of_lt early)
  have := d.source
  have := show d.G=1000000*d.R from rfl
  omega

theorem forecasts (lo : p≤θ) (hi : θ≤p+2*d.H) (h : C.aim θ r q) :
    C.covered θ r.bit (C.predict θ r.bit) q := by
  intro n early
  have := C.monotone (Nat.le_of_lt early)
  have := (ok.aimed lo hi h).2.2.1
  have := (ok.advanced lo hi r.bit n).2.1
  have bound : n<120 := by
    apply Nat.lt_of_not_le
    intro bad
    have := Nat.mul_le_mul_right (d.G-2*d.R) (show 120≤n+1 by omega)
    have := d.source
    have := show d.G=1000000*d.R from rfl
    omega
  exact ⟨⟨_,bound⟩,rfl⟩

omit ok in
theorem choose_index {u v : Nat} (d : Scale) (lo : u+100*d.G≤v) (hi : v≤u+110*d.G) :
    ∃ i : Fin 10, u+(99+i.val)*d.G+d.G≤v ∧ v≤u+(99+i.val)*d.G+2*d.G := by
  let P := fun n : Nat => v≤u+(99+n)*d.G+2*d.G
  have test : P 9 := by unfold P; omega
  obtain ⟨n,reach,minimal⟩ := least_exists (P:=P) ⟨_,test⟩
  have := minimal 9 test
  refine ⟨⟨n,by omega⟩,?_,reach⟩
  change u+(99+n)*d.G+d.G≤v
  cases n with
  | zero => omega
  | succ n =>
    have fail : ¬P n := fun yes => Nat.not_succ_le_self _ (minimal _ yes)
    unfold P at fail
    rw [←Nat.add_assoc,Nat.succ_mul (99+n)]
    omega

theorem can_name (site : C.site p) (target : C.site q) (e : Bool)
    (lo : C.cost p+100*d.G≤C.cost q) (hi : C.cost q≤C.cost p+110*d.G)
    (h : History) :
    ∃ r : Packet, r.bit=e ∧ r.give=h ∧ C.aim (C.theta p) r q := by
  obtain ⟨i,floor,ceiling⟩ := choose_index d lo hi
  let n := 99+i.val
  have tick := ok.tick p site
  let f := C.advance (C.theta p) e (n-1)
  have num : 99≤n ∧ n≤108 := by unfold n; omega
  obtain ⟨pt,l,u⟩ := ok.advanced tick.1 tick.2 e (n-1)
  rw [show n-1+1=n by omega,Nat.mul_sub,Nat.mul_comm n (2*d.R)] at l
  rw [show n-1+1=n by omega,Nat.mul_add,Nat.mul_comm n (7*d.R)] at u
  change C.cost p+(n*d.G-2*d.R*n)≤C.cost f at l
  change C.cost f≤C.cost p+(n*d.G+7*d.R*n) at u
  change C.cost p+n*d.G+d.G≤C.cost q at floor
  change C.cost q≤C.cost p+n*d.G+2*d.G at ceiling
  have := Nat.mul_le_mul_left (2*d.R) num.2
  have := Nat.mul_le_mul_left (7*d.R) num.2
  have := d.source
  have := show d.G=1000000*d.R from rfl
  have late : f≤q := by
    apply Nat.le_of_not_gt
    intro rev
    have := C.monotone (Nat.le_of_lt rev)
    omega
  have cmp := ok.comparison pt late
  change C.cost q≤C.cost f+C.dist (C.theta f) q+2*d.R ∧
      C.cost f+C.dist (C.theta f) q≤C.cost q+2*d.R at cmp
  obtain ⟨k,rk⟩ := ok.rank (f:=f) (q:=q) pt ⟨target,by omega,by omega⟩
  exact ⟨⟨e,i,k,h⟩,rfl,rfl,rk⟩

end Valid
end Chart
end
end GSH.Avoider
