module

public import GSH.High.Late

@[expose] public section

/-!
At an A trial, every matching origin gives a genuine replay in
the same family of enlarged bands as the actual trajectory.
Only the entry at the cut itself may have an arbitrary product.
-/
set_option autoImplicit false
namespace GSH.High
open GSH.Avoider GSH.Scan GSH.Mix.Keys GSH.Mix.Runs GSH.Mix.Period
open GSH.Mix

variable {A M V : Type} {n k i j : Nat} {τ u v x y a t r : Int} {p q : Tier}
    {s z : Step} {F : Frame n τ k} {Z : Markers A F} {f h : Line A} {w b : Path}

variable {T : Action A M V} {c : Family n}

def rebase (p : Path) (d : Int) : Path :=
  fun i => ⟨(p i).raw+d,(p i).rep+d,(p i).bit⟩

theorem aligned_block (T : Action A M V) (ok : Aligned f h x y 0 v)
    (lo : y≤a) (hi : r≤y+v) :
    block T h a r=block T f (a+(x-y)) (r+(x-y)) := by
  unfold block
  have e := cut_sub ok (i:=a-y) (j:=r-y) (by omega) (by omega)
  rw [cut_shift,cut_shift,show y+(a-y)=a by omega,show y+(r-y)=r by omega,
    show x+(a-y)=a+(x-y) by omega, show x+(r-y)=r+(x-y) by omega] at e
  rw [e]

theorem early_range (b₀ : Track Z h u b) (y₀ : F.band c y) (ce : c.late=false)
    (li : c.h.val≤i) (hi : i<n) :
    let q := (F.lev (i+1))
    y≤(b i).raw+q.C-q.rho ∧ y≤(b (i+1)).rep ∧ cap q u+61*q.d≤y+30*F.N := by
  have : y<(F.lev i).M+(F.lev (i+1)).T+F.a := by
    by_cases eq : c.h.val=i
    · simp only [Frame.band,ce,Bool.false_eq_true,ite_false,eq] at y₀
      have := F.level (i:=i) (by omega)
      omega
    have := F.band_width y₀
    have := (F.grow (i:=c.h.val+1) (j:=i) (by omega) (by omega)).1
    have := F.prior_width (i:=i) (by omega)
    rcases F.strong hi with ⟨⟨_,_,_,_,_,_⟩,_,_,_,_,_,_,_,_,_,_,_,_⟩
    omega
  have := F.level (i:=i+1) (by omega)
  have := F.band_width y₀
  have := b₀.bounds i (by omega)
  have := b₀.step_bounds hi
  have := cap_range (F.strong hi) u
  rcases F.strong hi with ⟨⟨_,_,_,_,_,_⟩,_,_,_,_,_,_,_,_,_,_,_,_⟩
  dsimp only
  omega

theorem early_run (b₀ : Track Z h u b)
    (x₀ : F.band c x) (y₀ : F.band c y) (ce : c.late=false)
    (caps : EqualCaps F c.h.val t u x y) (same : Aligned f h x y 0 (30*F.N)) :
    (process Z f t).Run (rebase b (x-y)) c.h.val n := by
  have margin : -F.a≤x-y ∧ x-y≤F.a := by
    simp only [Frame.band,ce,Bool.false_eq_true,ite_false] at x₀ y₀
    omega
  have all (i : Nat) (li : c.h.val≤i) (hi : i<n) :
      ((process Z f t).band i).Reads
      ((process Z f t).next i ((rebase b (x-y)) i).raw) ((rebase b (x-y)) (i+1)) := by
    have src := b₀.bounds i (by omega)
    obtain ⟨past,_,bnd⟩ := early_range b₀ y₀ ce li hi
    have align : Aligned h f y x 0 (30*F.N) := fun j lo hi => (same j lo hi).symm
    have v := RowBounds.letters (Z i) (b₀.step i hi) (F.radpos hi)
      (F.dp hi) align past bnd
    rw [show cap (F.lev (i+1)) u+(x-y)=cap (F.lev (i+1)) t by
      have := caps i li hi;omega,
      show (b i).raw+(F.lev (i+1)).C+(x-y)=(b i).raw+(x-y)+(F.lev (i+1)).C by omega] at v
    rw [band_at _ _ _ hi]
    exact agrees_read Z f t hi (reference (x:=(b i).raw+(x-y)) _ _ _ hi (by omega)
      (by omega)) v
  exact ⟨⟨_,all _ (Nat.le_refl _) c.h.isLt⟩,fun i lo hi => all i (by omega) hi⟩


theorem early_lower (b₀ : Track Z h u b) (y₀ : F.band c y) (ce : c.late=false)
    (li : c.h.val<i) (hi : i≤n) : y≤(b i).rep := by
  cases i with
  | zero => omega
  | succ i => exact (early_range b₀ y₀ ce (by omega) (by omega : i<n)).2.1

theorem early_replay (b₀ : Track Z h u b)
    (x₀ : F.band c x) (y₀ : F.band c y) (ce : c.late=false)
    (p : PriorOK T c.h.val b h (tape (block T f) w n) (w c.h.val).bit)
    (caps : EqualCaps F c.h.val t u x y) (same : Aligned f h x y 0 (30*F.N))
    (limit : r≤25*F.N) :
    Replay (process Z f t) (block T f) (x+r) w (rebase b (x-y)) c.h.val
      (tape (block T h) b n) (last (block T h) (y+r) b n) := by
  have pos := F.positive
  refine ⟨early_run b₀ x₀ y₀ ce caps same,p.1,?_,?_,?_⟩
  · intro i e
    simp only [tape,edge,e,rebase,p.2]
  · intro i lo
    have := i.isLt
    have := F.band_width y₀
    have := F.level (i:=i.val+1) (by omega)
    have := b₀.bounds (i.val+1) (by omega)
    have lb := early_lower b₀ y₀ ce lo (by omega)
    have eq := aligned_block T same (r:=(b (i.val+1)).rep) lb (by omega)
    simp only [tape,edge,rebase,eq]
  · have lo := early_lower b₀ y₀ ce c.h.isLt (Nat.le_refl _)
    have eq := aligned_block T same (r:=y+r) lo (by omega)
    rw [show y+r+(x-y)=x+r by omega] at eq
    simp only [last,rebase,eq]

end GSH.High

