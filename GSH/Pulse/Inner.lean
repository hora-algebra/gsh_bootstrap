module

public import GSH.Pulse.Arms

@[expose] public section

/-!
The small-period inner family of §15.1 is built before actual cap
ranges are known. It can use a phase claim modulo q times the common
exponent. The possible back marker at the first unbounded answer is
retained.
-/
set_option autoImplicit false
namespace GSH.Pulse
open GSH.High GSH.Scan GSH.Avoider GSH.Mix.Period
open scoped Classical
open GSH.Mix.Phases (product prod_pos)
noncomputable section
variable {A M V C E H D : Type} {n k i j a m : Nat} {τ t x y o u r : Int}
  {F : High.Frame n τ k} {Z : Markers A F} {f h : Line A} {w b : Path}
  {T : Action A M V} {v : High.Vector M n} {z : Flags n}

variable {q l x' y' : Int} {g : Line A}

structure Interior (F : High.Frame n τ k) (w : Path) (j : Nat) (q l r : Int) : Prop where
  count : j≤n
  early : SmallBefore F w j
  far : j<n → (F.lev (j+1)).B ≤ 3*(w (j+1)).raw
  start : j<n → l≤(F.lev (j+1)).W
  finish : (F.lev n).M+τ*q≤r
  pos : 0<q
  short : ∀ i, j≤i → i<n → q<(F.lev (i+1)).d

namespace Interior
variable (h₀ : Interior F w j q l r) (p : Track Z f t w)
    (per : Periodic q g) (word : Same l r f g)
    (a₀ : Track Z f u b)

include h₀ in
theorem preceding (lo : j<i) (hi : i≤n) : l≤(F.lev i).M := by
  have grow := F.grow (i:=j+1) (j:=i) (by omega) hi
  have := h₀.start (by omega)
  rcases F.strong (i:=j) (by omega) with ⟨⟨_,_,_,_,_,_⟩,_,_,_,_,_,_,_,_,_,_,_,_⟩
  omega

include h₀ p a₀ in
theorem before (hi : i≤j) : w i=b i :=
  prefix_eq p a₀ h₀.count (fun _ _ _ => rfl) (.inr h₀.early) hi

include h₀ p a₀ in
theorem also_far (hi : j<n) : (F.lev (j+1)).B ≤ 3*(b (j+1)).raw := by
  have e := before h₀ p a₀ (Nat.le_refl j)
  have d := h₀.far hi
  apply Int.le_of_not_gt
  intro no
  have := a₀.bounds (j+1) hi
  have eq := step_eq a₀ p hi (fun _ _ _ => rfl) (congrArg Step.raw e.symm)
    (.inr (by omega))
  rw [eq] at no
  omega

include h₀ per word in
theorem absent (s : Track Z f u b) (lo : j≤i) (hi : i<n)
    (place : l≤x) (le : x≤(b (i+1)).raw) :
    ¬(Z i).future f x := by
  have := s.step_bounds hi
  have := h₀.finish
  have := Int.mul_pos F.tp h₀.pos
  have := h₀.short i lo hi
  have := F.grow (i:=i+1) hi (Nat.le_refl n)
  have := F.dp hi
  exact (Z i).excluded ⟨q,g,h₀.pos,by omega,per,word⟩ (by omega) (by omega)

include h₀ p per word a₀ in
theorem sat (lo : j≤i) (hi : i<n) :
    (b (i+1)).raw=cap (F.lev (i+1)) u := by
  rcases (a₀.step i hi).first.capOrHit with eq|hit
  · exact eq
  have above : l≤(b (i+1)).raw := by
    by_cases e : i=j
    · subst i
      have := also_far h₀ p a₀ hi
      have := h₀.start hi
      rcases F.strong hi with ⟨⟨_,_,_,_,_,_⟩,_,_,_,_,_,_,_,_,_,_,_,_⟩
      omega
    have := h₀.preceding (i:=i) (by omega) (by omega)
    have := a₀.step_bounds hi
    omega
  exact (h₀.absent per word a₀ lo hi above (Int.le_refl _) hit).elim

include h₀ per word in
theorem no_back (s : Track Z f u b) (lo : j<i) (hi : i<n) :
    (b (i+1)).bit=false := by
  cases e : (b (i+1)).bit with
  | false => rfl
  | true =>
    have := h₀.preceding lo (by omega)
    have bounds := s.step_bounds hi
    exact (h₀.absent per word s (by omega) hi (x:=(b (i+1)).rep)
      (by omega) (by omega) ((s.step i hi).backHit e).1).elim

include h₀ p a₀ in
theorem unchanged_back (hi : j<n) (back : (w (j+1)).bit=true) :
    (b (j+1)).bit=true ∧ (b (j+1)).rep=(w (j+1)).rep := by
  obtain ⟨hit,length,late⟩ := (p.step j hi).backHit back
  have eq := h₀.before p a₀ (Nat.le_refl j)
  exact (a₀.step j hi).findBack (F.sep Z f hi) _ hit (by rw [←eq];exact length)
    (by rw [←eq];exact late)

include h₀ p per word a₀ in
theorem bit (hi : i≤n) : (w i).bit=(b i).bit := by
  by_cases le : i≤j
  · rw [before h₀ p a₀ le]
  cases i with
  | zero => omega
  | succ i =>
    by_cases e : i=j
    · subst i
      cases bw : (w (j+1)).bit with
      | true => exact (h₀.unchanged_back p a₀ hi bw).1.symm
      | false =>
        cases bb : (b (j+1)).bit with
        | false => rfl
        | true =>
          have sm : SmallBefore F b j := by
            intro i lo
            rw [←h₀.before p a₀ (i:=i+1) lo]
            exact h₀.early i lo
          have h₁ : Interior F b j q l r :=
            { h₀ with early := sm, far := h₀.also_far p a₀ }
          exact (Bool.noConfusion (bw.symm.trans (h₁.unchanged_back a₀ p hi bb).1))
    rw [h₀.no_back per word p (by omega) hi,h₀.no_back per word a₀ (by omega) hi]

include h₀ p per word a₀ in
theorem status : flags F t w=flags F u b := by
  funext i
  apply propext
  by_cases hi : i.val<j
  · have e := h₀.before p a₀ (i:=i.val+1) hi
    have sm : SmallBefore F b j := by
      intro i lo
      rw [←h₀.before p a₀ (i:=i+1) lo]
      exact h₀.early i lo
    exact iff_of_false (no_flags h₀.early t i hi) (no_flags sm u i hi)
  have a := i.isLt
  have f₁ := h₀.sat p per word p (i:=i.val) (by omega) a
  have f₂ := h₀.sat p per word a₀ (i:=i.val) (by omega) a
  have e := cap_range (F.strong a) t
  have d := cap_range (F.strong a) u
  exact iff_of_true (flag_on (by omega : (F.lev (i.val+1)).B≤(w (i.val+1)).raw) t a)
    (flag_on (by omega : (F.lev (i.val+1)).B≤(b (i.val+1)).raw) u a)

end Interior
end
end GSH.Pulse
