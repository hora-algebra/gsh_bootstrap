module

public import GSH.Coarse.Agreement

@[expose] public section

/-!
A mismatch is read at the true scalar with tolerance r. At the
same time both canonical lists at that scalar have the narrow/wide
relationship to the lists at every scalar within r.
-/
set_option autoImplicit false
namespace GSH.Coarse.Place
open GSH.Ordinary Pack Stages Multiple

variable {s k c : Nat} {δ : Int} {E : Fin s → Type} {D : Demand s}
    {G : Dispatch E D δ k c} {P : Place G}
    {t u : P.T} {a b α β r z z' ε : Int}

theorem nearby (pos : 0≤r) (l : P.L t α a) (h : P.R u β b)
    (low : -r≤ε) (high : ε≤r) (actual : z=(a+b+ε)%P.W.N) :
    ∃ x y, G.L t x ∧ G.R u y ∧
      ∀ j, Close ((base G.part).B j) (r+4) (x j+y j) (P.W.decode z j) := by
  obtain ⟨g,x,l,rfl⟩ := l
  obtain ⟨_,α',x',y,g',l',h,_,_,seen⟩ := h
  have room i := Coarse.tolerance pos P.pos (P.W.pos i) (P.div i)
    ((P.guard _).bound g) ((P.guard _).bound g') low high
  have view : P.W.decode (P.value u x'+(α'+b))=valSum x' y := by
    rw [←Int.add_assoc];exact seen
  have trueSum : z=(P.value t x+(α'+b)+(ε+α-α'))%P.W.N := by
    rw [actual,show P.value t x+α+b+ε=P.value t x+(α'+b)+(ε+α-α') by omega]
  refine ⟨x,y,l,h,?_⟩
  have point := Weights.tolerance (r:=r+2) (by omega) (P.valid l) (P.valid l') view
    (fun i => (room i).1) (fun i => (room i).2) trueSum (G.lb l) (G.rb h)
  simpa only [show r+2+2=r+4 by omega] using point

theorem cross (pos : 0≤r) (wide : r+4≤narrow δ) (different : t≠u)
    (l : P.L t α a) (h : P.R u β b)
    (low : -r≤ε) (high : ε≤r) (actual : z=(a+b+ε)%P.W.N) :
    P.read z=some (P.label t,P.label u) ∧ P.lists z false (P.label t,P.label u) := by
  obtain ⟨x,y,g,f,all⟩ := nearby pos l h low high actual
  have big : r+4≤δ := by unfold narrow at wide;omega
  exact ⟨G.cross different g f (fun j => loosen big (all j)),
    G.priority different g f (fun j => loosen wide (all j))⟩

theorem nested (pos : 0≤r) (wide : r+4≤narrow δ)
    (close : Close P.W.N r z z') {p : Pair E k} :
    P.lists z false p → P.lists z' true p :=
  G.nested (fun j => loosen (by omega) (stable_close pos P.W close j))

theorem small (P : Place G) (z : Int) (w : Bool) :
    Mix.Small (P.lists z w) (1+4*s) := G.short _ _

theorem confirmed (l : P.L t α a) (r : P.R t β b) : P.lists (a+b)=G.proposed t :=
  (accord l r).2.2.2.1

end GSH.Coarse.Place
