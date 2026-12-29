module

public import GSH.High.Actual
public import GSH.RowBounds.Translate

@[expose] public section

/-!
Earlier answers strictly before the lower bound of every cap
are independent of the scalar, even after an arbitrary continuation
of the letters beyond their reading windows.
-/
set_option autoImplicit false
namespace GSH.High
open GSH.Avoider GSH.Scan GSH.Mix.Keys GSH.Mix.Runs GSH.Mix.Period
open GSH.Mix

variable {A M V : Type} {n k i j : Nat} {τ u v x y a t r : Int} {p q : Tier}
    {s z : Step} {F : Frame n τ k} {Z : Markers A F} {f h : Line A} {w b : Path}

theorem Frame.dp (F : Frame n τ k) (a : i<n) : 0<(F.lev (i+1)).d := by
  rcases F.strong a with ⟨⟨_,_,_,_,_,_⟩,_,_,_,_,_,_,_,_,_,_,_,_⟩
  omega

theorem Frame.rp (F : Frame n τ k) (a : i<n) : 0<(F.lev (i+1)).rho := by
  rcases F.strong a with ⟨⟨_,_,_,_,_,_⟩,_,_,_,_,_,_,_,_,_,_,_,_⟩
  omega

theorem recapped {m : Line Prop} {z : Moving.Reading}
    (read : Moving.Reads m u u r x z)
    (early : u=v ∨ (z.answer<u ∧ z.answer<v)) :
    Moving.Reads m v v r x z := by
  rcases early with rfl|e
  · exact read
  exact ⟨⟨read.first.lo,by omega,fun _ => read.first.hit e.1,read.first.least⟩,
    read.backHit,read.noBack,fun h => by
      rw [ite_eq_left e.2]
      simpa only [ite_eq_left e.1] using read.repEq h⟩

theorem step_eq (b₁ : Track Z f t w) (b₂ : Track Z h u b) (le : i<n)
    (word : Same 0 (F.lev (i+1)).M f h)
    (prev : (w i).raw=(b i).raw)
    (free : t=u ∨ (w (i+1)).raw<(F.lev (i+1)).B) :
    w (i+1)=b (i+1) := by
  have room : (w i).raw+(F.lev (i+1)).C-(F.lev (i+1)).rho≥0 ∧
      cap (F.lev (i+1)) t + 61 * (F.lev (i+1)).d≤(F.lev (i+1)).M := by
    have := b₁.bounds i (by omega)
    have := cap_range (F.strong le) t
    rcases F.strong le with ⟨⟨_,_,_,_,_,_⟩,_,_,_,_,_,_,_,_,_,_,_,_⟩
    omega
  have eq : Aligned f h 0 0 0 (F.lev (i+1)).M := by
    intro r l u
    simpa only [shift,Int.zero_add] using word r l u
  have a := RowBounds.letters (Z i) (b₁.step i le) (F.radpos le) (F.dp le)
    eq room.1 (by omega)
  simp only [Int.sub_self,Int.add_zero,RowBounds.move,reading,prev] at a
  have time : cap (F.lev (i+1)) t=cap (F.lev (i+1)) u ∨
      ((w (i+1)).raw<cap (F.lev (i+1)) t ∧ (w (i+1)).raw<cap (F.lev (i+1)) u) := by
    rcases free with rfl|e
    · exact .inl rfl
    have := cap_range (F.strong le) t
    have := cap_range (F.strong le) u
    exact .inr (by omega)
  have := F.rp le
  exact reading_inj ((recapped a time).unique (b₂.step i le) (F.sep Z h le)
    (by unfold Moving.Near;omega))

def SmallBefore (F : Frame n τ k) (w : Path) (j : Nat) :=
  ∀ i, i<j → 3*(w (i+1)).raw<(F.lev (i+1)).B

theorem prefix_eq (a : Track Z f t w) (d : Track Z h u b) (le : j≤n)
    (word : Same 0 (F.lev j).M f h)
    (free : t=u ∨ SmallBefore F w j) (ii : i≤j) : w i=b i := by
  induction i with
  | zero => exact a.init.trans d.init.symm
  | succ i ih =>
    have h' : i+1≤j := ii
    have grow := F.grow h' le
    apply step_eq a d (by omega) (fun x lo hi => word x lo (by omega))
      (congrArg Step.raw (ih (by omega)))
    exact free.imp_right fun ok => by
      have := ok i (by omega)
      have := a.bounds (i+1) (by omega)
      omega


variable {T : Action A M V}

theorem same_data (a : Track Z f t w) (d : Track Z h u b) (le : j≤n)
    (word : Same 0 (F.lev j).M f h)
    (free : t=u ∨ SmallBefore F w j) (ii : i<j) :
    edge (block T f) w i=edge (block T h) b i := by
  have prev := a.bounds i (by omega)
  have next := a.bounds (i+1) (by omega)
  have high := F.grow (i:=i+1) (by omega) le
  unfold edge block
  rw [←prefix_eq a d le word free (show i≤j by omega),
      ←prefix_eq a d le word free (show i+1≤j by omega),
      cut_sub word (i:=(w i).rep) (j:=(w (i+1)).rep) (by omega) (by omega)]

theorem visible_data (T : Action A M V) (a : Track Z f t w) (d : Track Z h t b)
    (ez : (F.lev n).M≤x) (word : Same 0 x f h) :
    tape (block T f) w n=tape (block T h) b n ∧
    last (block T f) x w n=last (block T h) x b n := by
  have prior : Same 0 (F.lev n).M f h := fun _ l u => word _ l (by omega)
  constructor
  · funext i
    exact same_data a d (Nat.le_refl _) prior (.inl rfl) i.isLt
  · unfold last block
    rw [←prefix_eq a d (Nat.le_refl _) prior (.inl rfl) (Nat.le_refl n),
        cut_sub word (a.bounds n (Nat.le_refl _)).1 (Int.le_refl x)]

def PriorOK (T : Action A M V) (j : Nat) (w : Path) (f : Line A)
    (front : Trial.Tape (M × Bool) n) (pre : Bool) :=
  (∀ i : Fin n, i.val<j → edge (block T f) w i.val=front i) ∧ (w j).bit=pre

theorem small_fixed (a : Track Z f t w) (d : Track Z h u b)
    (le : j≤n) (sm : SmallBefore F w j)
    (word : Same 0 (F.lev j).M f h) (T : Action A M V) :
    SmallBefore F b j ∧ PriorOK T j b h (tape (block T f) w n) (w j).bit := by
  have eq := fun i z => prefix_eq a d le word (.inr sm) (i:=i) z
  refine ⟨?_,fun i lo => (same_data a d le word (.inr sm) lo).symm,?_⟩
  · intro i lo
    rw [←eq (i+1) (by omega)]
    exact sm i lo
  · rw [eq j (Nat.le_refl _)]

end GSH.High

