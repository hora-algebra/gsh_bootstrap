module

public import GSH.Mix.Reset

@[expose] public section

/-!
Delayed visibility in both directions and invariance under all
whole-period translations inside a sufficiently long pure interval.
-/

set_option autoImplicit false
namespace GSH.Mix.Tiles.Program

variable {P B x z o o' j : Int} {l r r' : List Int}
variable (a : Program P B)

/-- Delete all signals invisible to a suffix query. -/
theorem right (earlier : l.Pairwise (· < ·)) (o x : Int) :
    a.run o l x=a.run o (l.filter (fun z => decide (x+a.delay<z))) x := by
  induction l with
  | nil => rfl
  | cons y ys ih =>
    obtain ⟨low,tail⟩ := List.pairwise_cons.mp earlier
    by_cases before : y≤x+a.delay
    · rw [run,a.retained (a.run_ok _ _) before]
      rw [List.filter_cons,ite_eq_right (by simpa using show ¬x+a.delay<y by omega)]
      exact ih tail
    · have same : (y::ys).filter (fun z => decide (x+a.delay<z))=y::ys := by
        apply List.filter_eq_self.mpr
        intro v mem
        apply decide_eq_true
        rcases List.mem_cons.mp mem with eq | h
        · omega
        have := low _ h
        omega
      rw [same]

/-- A known later signal removes dependence on every farther
signal, even if the right boundary initialization changes. -/
theorem fixed (gap : ∀ y, y ∈ l → y-a.delay<z-a.lead)
    (query : x<z-a.lead) :
    a.run o (l++z::r) x=a.run o' (l++z::r') x := by
  induction l generalizing x with
  | nil =>
    simp only [List.nil_append,run]
    rw [a.left (a.run_ok _ _) query,a.left (a.run_ok _ _) query]
  | cons y ys ih =>
    have past : ∀ w, w ∈ ys → w-a.delay<z-a.lead :=
      fun w h => gap w (by simp [h])
    simp only [List.cons_append,run]
    exact a.depends (ih past (gap y (by simp))) (ih past query)

theorem from_both (gap : ∀ y, y ∈ l → y-a.delay<z-a.lead)
    (sorted : (l++z::r).Pairwise (· < ·))
    (query : x<z-a.lead) (seen : x+a.delay<z) :
    a.run o (l++z::r) x=
      a.run o' (l.filter (fun y => decide (x+a.delay<y))++[z]) x := by
  have first := a.fixed (o:=o) (o':=o') (r:=r) (r':=[]) gap query
  have pair : (l++[z]).Pairwise (· < ·) := by
    have tail : l++z::r=(l++[z])++r := by simp
    rw [tail] at sorted
    exact (List.pairwise_append.mp sorted).1
  rw [first,a.right pair]
  simp [seen]

/-- No assumption on the grid beyond the far edge of the current
pure interval. Only signals which could change just one of the two
queries, or put either of them inside a reset, have to be absent. -/
theorem translate (o : Int) (nonneg : 0≤j*a.S)
    (clear : ∀ z, z ∈ l → z≤x+a.delay ∨ x+j*a.S<z-a.lead) :
    a.run o l (x+j*a.S) = (a.run o l x).move (j*a.S) := by
  induction l with
  | nil => exact periodic_move _ _ _ _ _
  | cons y ys ih =>
    rw [run]
    rcases clear y (by simp) with before | beyond
    · rw [a.retained (a.run_ok _ _) (by omega),a.retained (a.run_ok _ _) before]
      exact ih (fun z h => clear z (by simp [h]))
    · rw [a.left (a.run_ok _ _) beyond,a.left (a.run_ok _ _) (by omega)]
      exact periodic_move _ _ _ _ _

theorem window (o : Int) {p t : Int} (nonneg : 0≤j*a.S)
    (clear : ∀ z, z ∈ l → p+a.delay<z → z≤t+j*a.S+a.lead → False) :
    ∀ x, p≤x → x≤t →
     a.run o l (x+j*a.S)=(a.run o l x).move (j*a.S) := by
  intro x lo hi
  apply a.translate o nonneg
  intro z mem
  by_cases seen : z≤x+a.delay
  · exact Or.inl seen
  by_cases far : x+j*a.S<z-a.lead
  · exact Or.inr far
  exact False.elim (clear _ mem (by omega) (by omega))

variable {g lead h : Int}

theorem enough_room (pos : 0<P) (large : 10^8*((10000*P+1)^3)≤g) (width : g≤33*lead) :
    P*span 100000000 P+10000000*P+P+50*P≤lead := by
  let x := 10000*P+1
  have big : 100000000*(x*x*x)≤g := by
    change 100000000*((10000*P+1)*(10000*P+1)*(10000*P+1))≤g
    simp only [Int.pow_succ,Int.pow_zero,Int.one_mul] at large
    exact large
  have xl : 10000*P≤x := by unfold x; omega
  have xp : 0≤x := by unfold x; omega
  have sq : (10000*P)*(10000*P) ≤ x*x :=
    Int.mul_le_mul xl xl (by omega) xp
  have cube := Int.mul_le_mul_of_nonneg_left (show 1≤x by omega) (Int.mul_nonneg xp xp)
  have identity : (10000*P)*(10000*P)=100000000*(P*P) := by grind
  have split : P*span 100000000 P=100000000*(P*P)+P := by unfold span;grind
  have powers := Int.mul_le_mul_of_nonneg_right (show 1≤P by omega) (Int.le_of_lt pos)
  omega

/-- Numeric specialization in §11.5. The scale P is ND, and
B=1000K₁. Only lead = b₀/3 needs to be retained here. -/
def large (pos : 0<P) (hbig : 100000000≤h)
    (big : 10^8*((10000*P+1)^3)≤g) (band : g≤33*lead) :
    Program P (10000000*P) where
  h := h
  W := 100000000
  delay := 50*P
  lead := lead
  size := by
    have := Int.mul_le_mul_of_nonneg_right hbig (Int.le_of_lt pos)
    exact ⟨pos,by omega,by decide,by unfold span;omega,by omega,by omega⟩
  room := enough_room pos big band

theorem period_choice {T bound : Int} (pos : 0<P) (good : 0<T) :
    ∃ h, 100000000≤h ∧ bound<span h P ∧ span h P%T=1%T := by
  let v := max 100000000 (bound+1)
  let h := v*T
  have a := Int.mul_le_mul_of_nonneg_left (show 1≤T by omega) (show 0≤v by unfold v;omega)
  have hv : v≤h := by unfold h;omega
  have mul := Int.mul_le_mul_of_nonneg_left (show 1≤P by omega) (show 0≤h by unfold v at *;omega)
  refine ⟨h,by unfold v at *;omega,?_,?_⟩
  · unfold span
    unfold v at *
    omega
  · rw [show span h P=1+(v*P)*T by unfold h span; grind,Int.add_mul_emod_self_right]

end GSH.Mix.Tiles.Program
