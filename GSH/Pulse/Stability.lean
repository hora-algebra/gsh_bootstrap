module

public import GSH.Pulse.Inner

@[expose] public section

/-!
Independent movements of two endpoints in the same periodic strip.
A product is compared in the direction of its action, with a
saturated interval before and after the moving endpoints.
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

open GSH.Mix.Residues (down congr_add)

def Movable (q τ l r x y : Int) :=
  x=y ∨ x%(q*τ)=y%(q*τ) ∧ l≤x-τ*q ∧ l≤y-τ*q ∧ x+τ*q≤r ∧ y+τ*q≤r

theorem moved (T : Action A M V) (small : GSH.Mix.Small (fun _ : M => True) m)
    (pq : 0<q) (per : Periodic q g) (word : Same l r f g)
    (left : Movable q (product m) l r x x') (right : Movable q (product m) l r y y')
    (lo : x+product m*q≤y) (hi : x'+product m*q≤y)
    (other : x'+product m*q≤y') :
    block T f x y=block T f x' y' := by
  apply Eq.trans (b:=block T f x' y)
  · rcases left with eq|⟨e,h₁,h₂,h₃,h₄⟩
    · rw [eq]
    rcases Int.le_total x x' with le|le
    · exact (GSH.Mix.Products.split (GSH.Late.segments T f) small pq per word e le
        h₁ h₄ (Int.le_refl _) hi).2
    exact (GSH.Mix.Products.split (GSH.Late.segments T f) small pq per word e.symm le
      h₂ h₃ (Int.le_refl _) lo).2.symm
  rcases right with eq|⟨e,h₁,h₂,h₃,h₄⟩
  · rw [eq]
  rcases Int.le_total y y' with le|le
  · exact (GSH.Mix.Products.split (GSH.Late.segments T f) small pq per word e le
      h₁ h₄ (u:=x') (by omega) (Int.le_refl _)).1
  exact (GSH.Mix.Products.split (GSH.Late.segments T f) small pq per word e.symm le
    h₂ h₃ (u:=x') (by omega) (Int.le_refl _)).1.symm

namespace Interior
variable (h₀ : Interior F w j q l r) (p : Track Z f t w)
    (per : Periodic q g) (word : Same l r f g)
    (a₀ : Track Z f u b) (phase : t%(q*τ)=u%(q*τ))

include h₀ in
theorem warm (lo : j≤i) (hi : i<n) :
    τ*q≤τ*(F.lev (i+1)).d :=
  Int.mul_le_mul_of_nonneg_left (Int.le_of_lt (h₀.short i lo hi)) (Int.le_of_lt F.tp)

include h₀ in
theorem capInside (lo : j≤i) (hi : i<n) (t : Int) :
    l≤cap (F.lev (i+1)) t-τ*q ∧ cap (F.lev (i+1)) t+τ*q≤r := by
  have := h₀.warm lo hi
  have := h₀.start (by omega)
  have := h₀.finish
  have := F.grow (i:=j+1) (j:=i+1) (by omega) hi
  have := F.grow (i:=i+1) hi (Nat.le_refl n)
  have := cap_range (F.strong hi) t
  rcases F.strong hi with ⟨⟨_,_,_,_,_,_⟩,_,_,_,_,_,_,_,_,_,_,_,_⟩
  omega

include h₀ phase in
theorem capPhase (lo : j≤i) (hi : i<n) :
    cap (F.lev (i+1)) t%(q*τ)=cap (F.lev (i+1)) u%(q*τ) := by
  have g := F.growth i hi
  have cd := Int.dvd_trans (g.phase q h₀.pos (h₀.short i lo hi)) g.order
  apply congr_add rfl
  rw [Int.emod_emod_of_dvd _ cd,Int.emod_emod_of_dvd _ cd,phase]

include h₀ p per word a₀ phase in
theorem rep (hi : i≤n) :
    Movable q τ l r (w i).rep (b i).rep := by
  by_cases le : i≤j
  · exact .inl (congrArg Step.rep (h₀.before p a₀ le))
  cases i with
  | zero => omega
  | succ i =>
    have low : j≤i := by omega
    have b' := h₀.bit p per word a₀ (i:=i+1) hi
    cases e : (w (i+1)).bit with
    | true =>
      by_cases s : i=j
      · subst i
        exact .inl (h₀.unchanged_back p a₀ hi e).2.symm
      have z := h₀.no_back per word p (i:=i) (by omega) hi
      simp [e] at z
    | false =>
      have ll := h₀.capInside low hi t
      have rr := h₀.capInside low hi u
      rw [(p.step_bounds (i:=i) hi).2.2.2.2.2.2.1 e,
        (a₀.step_bounds (i:=i) hi).2.2.2.2.2.2.1 (b'.symm.trans e),
        h₀.sat p per word p low hi,h₀.sat p per word a₀ low hi]
      exact .inr ⟨h₀.capPhase phase low hi,ll.1,rr.1,ll.2,rr.2⟩

include h₀ in
theorem width {d : Path} (s : Track Z f t d) (a₀ : Track Z f u b) (lo : j≤i) (hi : i<n) :
    (d i).rep+τ*q≤(b (i+1)).rep := by
  have := h₀.warm lo hi
  have := s.bounds i (by omega)
  have := a₀.bounds i (by omega)
  have := a₀.step_bounds hi
  rcases F.strong hi with ⟨⟨_,_,_,_,_,_⟩,_,_,_,_,_,_,_,_,_,_,_,_⟩
  omega

end Interior
end
end GSH.Pulse
