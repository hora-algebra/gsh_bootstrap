module

public import GSH.Mixed.Core.Transport

@[expose] public section

/-!
Sections 26.4–5. P is an actual historical trajectory of the
simulation on line A. B is the line using the forced soft receipt at
its own post s. The two lines may differ in the initial collar as
allowed by Line.Common. The actual history and the initial chart are
not identified. The conclusions use concrete new paths.

A successful installation at a later post must have a remaining
cap strictly beyond B's old cap. This still allows a terminal, which
has the upper bound A.bound on the old side. An on-orbit high has
to use a genuine reachable post even if its own installation fails.
-/
set_option autoImplicit false
namespace GSH.Recall.Path
open Line

variable {A B : Line} {P : Path A}
variable {s R d i j m : Nat}

/-- Reachability at a reinstatement together with the cap test already
forces the strict upper age bound. -/
theorem old_witness (can : P.Reachable i j) (post : A.post (P.time i))
    (old : R ≤ j-i)
    (before : P.time j < A.chart.step (P.time i) d) :
    P.Witness R d i j := by
  have young : j-i < d := by
    by_cases stale : d ≤ j-i
    · have e := A.chart.order_time stale (P.time i)
      rw [←can.span.finish] at e
      omega
    · omega
  exact ⟨can,post,old,young⟩

theorem forced_alignment (common : A.Common B s) (valid : B.site s)
    (w : P.Witness R d i j) (later : s < P.time i) :
    ∃ n k, ∃ live : B.chart.step s n < B.bound,
      0 < k ∧ n = k + (j-i) ∧
      Aligned P (fresh B s n valid live) s i j k n ∧
      (fresh B s n valid live).Witness R d k n := by
  have li := P.live _ (Nat.le_trans (Nat.le_of_lt w.order) w.inside)
  have lj := P.live _ w.inside
  have post := common.mandatory later li w.raw
  obtain ⟨k,hk⟩ := B.chart.reaches post (Nat.le_of_lt later)
  have positive : k > 0 := by
    cases k with
    | zero => simp at hk; omega
    | succ k => omega
  have seen : B.chart.step s (k+(j-i)) = P.time j := by
    rw [B.chart.step_add,hk,←common.orbit (Nat.le_of_lt later),w.orbit]
  have live : B.chart.step s (k+(j-i)) < B.bound := by rwa [seen,←common.stop]
  have align : Aligned P (fresh B s _ valid live) s i j k (k+(j-i)) :=
    ⟨common,later,hk.symm,seen.symm,w.toReachable.span,
       fresh_span _ _ (Nat.le_add_right _ _)⟩
  have hit := fresh_can valid live positive (by have := w.order; omega)
  exact ⟨_,k,live,positive,rfl,align,align.carry w hit⟩

/-- V, including the terminal case. The old and the forced lines
may retain different older entries. Every eligible lookup through
the chosen witness is common. -/
theorem carryV (common : A.Common B s) (valid : B.site s)
    (can : P.Reachable i j) (posted : A.post (P.time i))
    (old : R ≤ j-i) (within : P.time j ≤ B.chart.step s d)
    (late : B.chart.step s d < A.chart.step (P.time i) d) :
    ∃ n k, ∃ live : B.chart.step s n < B.bound,
      0 < k ∧ n ≤ d ∧ n = k + (j-i) ∧
      Aligned P (fresh B s n valid live) s i j k n ∧
      (fresh B s n valid live).Witness R d k n ∧
      (∀ a, a ≤ R → P.recent j a = (fresh B s n valid live).recent n a) := by
  have w := old_witness can posted old (Nat.lt_of_le_of_lt within late)
  have later := common.late_post (Nat.le_refl _) late
  obtain ⟨n,k,live,pos,time,align,hit⟩ := forced_alignment common valid w later
  have atQ : P.time j = B.chart.step s n := align.finish
  rw [atQ] at within
  exact ⟨n,k,live,pos,B.chart.time_iff.mp within,time,align,hit,align.recent old⟩

/-- A genuine old ordinary target after the new cap forces the late
old-cap premise of carryV. -/
theorem ordinary_late {z : Nat} (actual : z < A.bound)
    (cutoff : A.Fewer (P.time i) d z)
    (late : B.chart.step s d < z) :
    B.chart.step s d < A.chart.step (P.time i) d :=
  Nat.lt_of_lt_of_le late ((A.fewer_iff (Nat.le_of_lt actual)).mp cutoff)

theorem terminal_late (common : A.Common B s) (cap : B.chart.step s d < B.bound)
    (cutoff : A.Fewer (P.time i) d A.bound) :
    B.chart.step s d < A.chart.step (P.time i) d := by
  rw [←common.stop] at cap
  exact Nat.lt_of_lt_of_le cap ((A.fewer_iff (Nat.le_refl _)).mp cutoff)

/-- H paying at visit m with a compulsory post from visit i, where
i < j and visit j is the intended handover. H needs that actual
witness at m even when it installs nothing. At j we prove only the
on-orbit appointment and the elapsed count. The earlier short list
is not yet asserted to be common. -/
theorem carryH_prior (common : A.Common B s) (valid : B.site s)
    (w : P.Witness R d i m) (before : i < j)
    (within : P.time j ≤ B.chart.step s d)
    (late : B.chart.step s d < P.time m) (visible : j ≤ P.last) :
    ∃ z k q, ∃ live : B.chart.step s z < B.bound,
      0 < k ∧ k < q ∧ q ≤ d ∧ q < z ∧ B.chart.step s q = P.time j ∧
      z = q + (m-j) ∧
      Aligned P (fresh B s z valid live) s i m k z ∧
      (fresh B s z valid live).Witness R d k z ∧
      (∀ a, a ≤ R → P.recent m a = (fresh B s z valid live).recent z a) := by
  have future := Nat.lt_of_le_of_lt within late
  have order : j < m := by
    by_cases bad : m ≤ j
    · have := P.order bad visible
      omega
    · omega
  have late' := late
  rw [←w.orbit] at late'
  have later := common.late_post (Nat.le_of_lt w.young) late'
  obtain ⟨z,k,live,pos,time,align,hit⟩ := forced_alignment common valid w later
  have part := align.truncated (Nat.le_of_lt before) (Nat.le_of_lt order)
  have eq : B.chart.step s (k+(j-i)) = P.time j := part.finish.symm
  have len : k+(j-i) ≤ d := B.chart.time_iff.mp (by rwa [eq])
  exact ⟨z,k,k+(j-i),live,pos,by omega,len,by omega,eq,
    by omega,align,hit,align.recent w.mature⟩

/-- A fresh general handover at q erases positions strictly before q.
At q itself a post must be retained. -/
def resetAt (B : Line) (q z : Nat) (valid : B.site q)
    (live : B.chart.step q z < B.bound) : Path B :=
  straight B q z valid live (fun _ => 0) (fun _ _ => Nat.zero_le _) (fun _ _ => Nat.le_refl _)

/-- H with its witness post on or after the handover. A general
appointment at the handover is possible in this branch. -/
theorem carryH_later (common : A.Common B s) (w : P.Witness R d i m)
    (after : j ≤ i) (span : P.Span j m)
    (far : A.theta s ≤ P.time j)
    (late : B.chart.step s d < P.time m) :
    ∃ z k, ∃ valid : B.site (P.time j), ∃ live : B.chart.step (P.time j) z < B.bound,
      k = i-j ∧ z = m-j ∧ z = k + (m-i) ∧ (k = 0 ↔ j = i) ∧
      Aligned P (resetAt B (P.time j) z valid live) s i m k z ∧
      (resetAt B (P.time j) z valid live).Witness R d k z ∧
      (∀ a, a ≤ R → P.recent m a = (resetAt B (P.time j) z valid live).recent z a) := by
  have jm := span.order
  have endm := span.inside
  have jj := Nat.le_trans jm endm
  have actual := P.live j jj
  have valid : B.site (P.time j) := by
    rw [←common.tail _ far actual]
    exact P.atSite _ jj
  have start := Nat.le_trans (Nat.le_of_lt (A.ahead _)) far
  have same : B.chart.step (P.time j) (m-j) = P.time m := by
    rw [←common.orbit start,←span.finish]
  have live : B.chart.step (P.time j) (m-j) < B.bound := by
    rw [same,←common.stop]; exact P.live _ endm
  have pre := span.narrow (Nat.le_refl j) after (Nat.le_of_lt w.order)
  have hit : B.chart.step (P.time j) (i-j) = P.time i := by
    rw [←common.orbit start,←pre.finish]
  have order := w.order
  have later : s < P.time i := by
    rw [←w.orbit] at late
    exact common.late_post (Nat.le_of_lt w.young) late
  let Q := resetAt B (P.time j) _ valid live
  have can : Q.Reachable (i-j) (m-j) := ⟨by omega,Nat.le_refl _,rfl,Nat.zero_le _⟩
  have align : Aligned P Q s i m (i-j) (m-j) :=
    ⟨common,later,hit.symm,same.symm,w.toReachable.span,can.span⟩
  exact ⟨_,i-j,valid,live,rfl,rfl,by omega,by omega,align,align.carry w can,
    align.recent w.mature⟩

end GSH.Recall.Path
