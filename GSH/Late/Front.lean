module

public import GSH.Late.Records

@[expose] public section

/-!
The left test is universal over continuations with the nominated
right collar. The collision with an intended sleeve entails agreement
through one additional marker key after the cut. Thus all clipped
products before the cut and the necessary bits are fixed.
-/
set_option autoImplicit false
namespace GSH.Late
open GSH.High GSH.Scan GSH.Avoider
open GSH.Mix.Keys GSH.Mix.Period GSH.Mix.Runs GSH.Mix.Products
open GSH.Mix.Moving (Reads Reading)

variable {A M V : Type} {n k i : Nat} {τ x y t l r U V' ρ : Int}
    {F : Frame n τ k} {Z : Markers A F} {f g u : Line A} {w b : Path}
    {j : Family n} {c : Word A}

theorem fixed {m v : Line Prop} {a b : Reading}
    (one : Reads m U U ρ l a) (two : Reads v V' V' ρ l b)
    (space : GSH.Mix.Moving.Spaced v ρ)
    (matchM : ∀ z, l-ρ≤z → z<x → (m z ↔ v z))
    (pos : 0<ρ) (left : l≤x) (room : x≤V') (post : x≤a.answer) :
    x≤b.answer ∧ a.back=b.back ∧ min a.rep x=min b.rep x := by
  have right : x≤b.answer := by
    by_cases cut : b.answer<x
    · have h := two.first.lo
      have t := two.first.hit (by omega)
      have := one.first.least _ ((matchM _ (by omega) cut).mpr t) h
      omega
    omega
  refine ⟨right,?_⟩
  cases e : a.back with
  | true =>
    obtain ⟨hit,lo,hi⟩ := one.backHit e
    obtain ⟨bit,same⟩ := two.findBack space _ ((matchM _ lo (by omega)).mp hit) lo hi
    simp [bit,same]
  | false =>
    have no : b.back=false := by
      cases bb : b.back with
      | false => rfl
      | true =>
        obtain ⟨hit,lo,hi⟩ := two.backHit bb
        have := one.noBack e _ ((matchM _ lo (by omega)).mpr hit) lo
        omega
    have h := one.repEq e
    have k := two.repEq no
    have := one.first.hi
    rw [no]
    refine ⟨rfl,?_⟩
    split at h <;> split at k <;> omega

theorem determined (pos : 0<(c.length:Int)) (a : sleeve F j c f x)
    (b : sleeve F j c g x) (already : Same 0 x f g) :
    Same 0 (x+(F.lev (j.h.val+1)).G) f g := by
  obtain ⟨a,pa,ca,ha⟩ := a
  obtain ⟨b,pb,cb,hb⟩ := b
  have matchW := same_of_cut (ca.trans cb.symm)
  have equal := one pos pa pb matchW
  subst b
  intro z lo hi
  by_cases e : z<x
  · exact already _ lo e
  have same := (ha (z-x) (by omega) (by omega)).trans (hb (z-x) (by omega) (by omega)).symm
  simpa only [shift,show x+(z-x)=z by omega] using same

theorem current (late : j.late=true) (on : F.band j x) (a : Track Z f t w)
    (d : Track Z g r b) (prev : w j.h.val=b j.h.val)
    (known : Same 0 (x+(F.lev (j.h.val+1)).G) f g)
    (post : x≤(w (j.h.val+1)).raw) :
    x≤(b (j.h.val+1)).raw ∧ (w (j.h.val+1)).bit=(b (j.h.val+1)).bit ∧
      min (w (j.h.val+1)).rep x=min (b (j.h.val+1)).rep x := by
  have width := margin on late
  have before := a.bounds j.h.val (by omega)
  have full := cap_range (F.strong j.h.isLt) r
  have second := d.step j.h.val j.h.isLt
  dsimp only at second
  rw [←prev] at second
  refine fixed (a.step _ j.h.isLt) second (F.sep Z g j.h.isLt)
    ?_ (F.rp j.h.isLt) (by omega) (by omega) post
  intro z lo hi
  have aligned : Aligned f g 0 0 0 (x+(F.lev (j.h.val+1)).G) := by
    intro i l h
    simpa only [shift,Int.zero_add] using known i l h
  have low : 0≤z := by
    rcases F.strong j.h.isLt with ⟨⟨_,_,_,_,_,_⟩,_,_,_,_,_,_,_,_,_,_,_,_⟩
    omega
  simpa only [Int.zero_add] using future_eq (Z j.h.val) (F.dp j.h.isLt) aligned low (by omega)

end GSH.Late
