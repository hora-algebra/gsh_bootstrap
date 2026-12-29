module

public import GSH.Mixed.Core.Path

@[expose] public section

/-!
Transport along the two ordinary suffixes after a common compulsory
post. There is no assumption of identical histories before this post.
The old path can have arbitrary earlier general payments and actual or
synthetic short lists. An access floor is irrevocable.
-/
set_option autoImplicit false
namespace GSH.Recall.Path

open Line
variable {A B : Line} {P : Path A} {Q : Path B}
variable {s i j u v R d : Nat}

/-- The entries at visits i,u are the common starting post, and the
entries at j,v are the common end. -/
structure Aligned (P : Path A) (Q : Path B) (s i j u v : Nat) : Prop where
  share : A.Common B s
  past : s < P.time i
  start : P.time i = Q.time u
  finish : P.time j = Q.time v
  left : P.Span i j
  right : Q.Span u v

namespace Aligned
variable (a : Aligned P Q s i j u v)
include a

theorem equal_steps {k : Nat} (h : i+k ≤ j) (e : u+k ≤ v) :
    P.time (i+k) = Q.time (u+k) := by
  rw [a.left.orbit h, a.right.orbit e,
    a.share.orbit (Nat.le_of_lt a.past),a.start]

theorem age : j-i = v-u := by
  have same := a.finish
  rw [a.left.finish,a.right.finish,
    a.share.orbit (Nat.le_of_lt a.past),a.start] at same
  exact B.chart.unique_time same

theorem past_time {k : Nat} (age : k ≤ j-i) :
    P.time (j-k) = Q.time (v-k) := by
  have e := a.age
  have l := a.left.order
  have r := a.right.order
  have eq := a.equal_steps (k:=j-i-k) (by omega) (by omega)
  rwa [show i+(j-i-k)=j-k by omega,show u+(j-i-k)=v-k by omega] at eq

theorem recent {r : Nat} (mature : r ≤ j-i) :
    ∀ k, k ≤ r → P.recent j k = Q.recent v k := by
  intro k small
  have ak := Nat.le_trans small mature
  have e := a.age
  have l := a.left.order
  have r := a.right.order
  rw [a.left.recent (by omega),a.right.recent (by omega),a.past_time ak]

theorem carry (prior : P.Witness R d i j) (can : Q.Reachable u v) :
    Q.Witness R d u v := by
  refine ⟨can,?_,?_,?_⟩
  · have live := P.live i (Nat.le_trans (Nat.le_of_lt prior.order) prior.inside)
    rw [←a.start,←a.share.post _ a.past live]
    exact prior.raw
  · rw [←a.age]; exact prior.mature
  · rw [←a.age]; exact prior.young

/-- The whole younger cache, including the fact that a packet is
missing, is common. Older entries really may differ. -/
theorem lookup {M : Type} {left right : Nat → Option M}
    (immutable : ∀ c, s < c → c < A.bound → left c = right c)
    (can : P.Reachable i j) (restore : Q.Reachable u v) :
    ∀ k, k ≤ j-i → P.peek left d j k = Q.peek right d v k := by
  intro k age
  by_cases ok : 0 < k ∧ k < d
  · have later : k ≤ v-u := a.age ▸ age
    rw [can.lookup ok.1 ok.2 age, restore.lookup ok.1 ok.2 later, ←a.past_time age]
    have start := can.order
    have fin := can.inside
    have before := P.order (i:=i) (j:=j-k) (by omega) (by omega)
    exact immutable _ (Nat.lt_of_lt_of_le a.past before) (P.live _ (by omega))
  · unfold peek
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]

theorem truncated {k : Nat} (t : i ≤ k) (w : k ≤ j) :
    Aligned P Q s i k u (u+(k-i)) := by
  have age := a.age
  have b := a.right.order
  have uk : u+(k-i) ≤ v := by omega
  have meet := a.equal_steps (k:=k-i) (by omega) uk
  rw [Nat.add_sub_of_le t] at meet
  exact ⟨a.share,a.past,a.start,meet,
    a.left.narrow (Nat.le_refl _) t w,
    a.right.narrow (Nat.le_refl _) (by omega) uk⟩

end Aligned

/-- A real ordinary continuation of any finite length. All entries are
available, starting at relative index 0. The floor at stage k can be
freely specified as a nondecreasing function at most k. -/
def straight (A : Line) (start n : Nat) (valid : A.site start)
    (live : A.chart.step start n < A.bound)
    (f : Nat → Nat) (good : ∀ k, k ≤ n → f k ≤ k)
    (mono : ∀ k, k < n → f k ≤ f (k+1)) : Path A where
  last := n
  time := A.chart.step start
  live i h := Nat.lt_of_le_of_lt (A.chart.order_time h start) live
  atSite i h := by
    cases i with
    | zero => exact valid
    | succ i => exact A.iterate_sites (Nat.zero_lt_succ _) (Nat.lt_of_le_of_lt (A.chart.order_time h start) live)
  general _ := false
  growing i _ := A.chart.adv _
  upper _ _ := Nat.le_refl _
  complete _ _ _ := rfl
  floor := f
  feasible := good
  restrict := mono
  drop _ _ h := Bool.false_ne_true h |>.elim
  recent i k := if k ≤ i then some (A.chart.step start (i-k)) else none
  newest i _ := by simp
  older i _ _ a := by simp

/-- No access to visits at or before a transferred V's own earlier
post start. The post for a later V must have strictly positive index. -/
def fresh (A : Line) (start n : Nat) (valid : A.site start)
    (live : A.chart.step start n < A.bound) : Path A :=
  straight A start n valid live (fun k => min k 1)
    (fun _ _ => Nat.min_le_left _ _) (fun k _ => by change min k 1 ≤ min (k+1) 1; omega)

theorem fresh_can {n : Nat} (valid : A.site s) (live : A.chart.step s n < A.bound)
    (proper : 0 < i) (late : i < n) : (fresh A s n valid live).Reachable i n :=
  ⟨late,Nat.le_refl _,rfl,by change min (n-1) 1 ≤ i; omega⟩

theorem fresh_span {n : Nat} (valid : A.site s) (live : A.chart.step s n < A.bound)
    (early : i ≤ n) : (fresh A s n valid live).Span i n :=
  ⟨early,Nat.le_refl _,fun _ _ _ => rfl⟩

end GSH.Recall.Path
