module

public import GSH.LowPulse.Panels

@[expose] public section

/-! The combined signal survives three arbitrary zero-left requests. -/
set_option autoImplicit false
namespace GSH.LowPulse
open Signals Pack Count
variable {k c : Nat} {δ : Int} {E : Fin 2 → Type} {D : Stages.Demand 2}
    {a : Ready E D δ k c} {H G C : Type} {p : Keys a H G C}

noncomputable section
open Classical
namespace Layer
variable (b : Layer p) {x y z : b.V} {t u : a.A} {h : H}

theorem missing (t : a.T) : Mix.Small (b.blocked t) 3 := by
  refine ⟨(List.finRange 3).map (b.locks t),by simp,?_⟩
  rintro i ⟨j,eq⟩
  exact List.mem_map.mpr ⟨j,(by decide : ∀ x : Fin 3, x ∈ List.finRange 3) j,eq⟩

theorem many (t : a.T) (r : Panel → Prop) (h : ∀ i, ¬b.blocked t i → r i) :
    13≤Mix.hits (List.finRange 16) r := by
  have e (s : List Panel) : s.length≤Mix.hits s r+Mix.hits s (b.blocked t) := by
    induction s with
    | nil => simp
    | cons i s ih =>
      rw [List.length_cons,Mix.hits_cons,Mix.hits_cons]
      by_cases m : b.blocked t i
      · simp only [m,↓reduceIte]; split <;> omega
      · simp only [m,h i m,↓reduceIte];omega
  have u := e (List.finRange 16)
  rw [List.length_finRange] at u
  have k := (b.missing t).hitsBound (l:=List.finRange 16) (by decide)
  omega

theorem force (different : t≠u)
    (first : p.target t=some h) (last : p.target u=some h)
    (l : b.L (a.onA t) x) (r : b.R (a.onA u) y)
    (near : ∀ i, Close p.pal.B 100 (x i+y i) (z i)) :
    b.mask z (p.group h) (p.color h) 100 := by
  apply b.many (a.onA u)
  intro i live
  have ra := b.restR r live
  by_cases block : b.blocked (a.onA t) i
  · refine ⟨by decide,diff_implies ?_ (a.separated different)⟩
    intro j _ k
    have e := near (i,p.group h,j)
    have d : y (i,p.group h,j)=p.pal.mark (p.color h) :=
      p.onebit ra ((p.active u).trans last) ((p.first u j).trans k)
    rw [b.lock l block _,Int.zero_add,d] at e
    exact classify_eq (p.narrow 100 (by decide)) e
  · exact p.force different first last (b.restL l block) ra (fun j => near (i,j))

theorem exact {t : a.T} (l : b.L t x) {h : H}
    (away : ∀ v, p.role t=some v → p.group h≠p.group v)
    (v : C) (r : Int) : b.mask (valSum x y) (p.group h) v r ↔ b.mask y (p.group h) v r := by
  unfold mask Keys.hit Keys.ballot row valSum
  simp only [b.off l away,Int.zero_add]

end Layer
end
end GSH.LowPulse

