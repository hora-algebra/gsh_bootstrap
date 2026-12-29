module

public import GSH.Lanes.Catalog

@[expose] public section

set_option autoImplicit false
namespace GSH.Lanes
open GSH.Recall GSH.Mixed GSH.Mixed.PacketSpec GSH.Dispatch GSH.Beacon
open scoped Classical
noncomputable section

variable {A B : Line} {I : Type} {p : Param} {F : GSH.Control.Book I}
    {P : Path A} {Q : Path B} {U : Tables p} {C : Catalog p}
    {n m i j k l q z r x y base other δ h d : Nat}
    {D : Intervals l} {post : Option Nat}

/-- These intervals certify just the shape of the chosen endpoint. -/
theorem justify (positive : 0<q)
    (w : ∀ j, post=some j → P.Witness p.L.R p.L.d j q) :
    ∃ it : Intervals 1, claimed p P it q post := by
  cases post with
  | none =>
    let it : Intervals 1 :=
      ⟨fun _ => False,fun h => h.elim,fun h => h.elim,fun h => h.elim,
        fun h => h.elim,fun h => h.elim⟩
    exact ⟨it,fun ⟨_,e,_⟩ => False.elim e⟩
  | some j =>
    let a : Award := ⟨2*q-1,q,.low,false⟩
    let b : Award := ⟨2*q,q+1,.low,true⟩
    have it : ∃ it : Intervals 1, it.wins b := by
      refine ⟨⟨fun u => u=a ∨ u=b,?_,?_,?_,?_,?_⟩,Or.inr rfl⟩
      · rintro _ (rfl|rfl) <;> simp only [a,b] <;> omega
      · rintro _ (rfl|rfl) <;> simp only [a,b] <;> omega
      · rintro _ _ (rfl|rfl) (rfl|rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl (Nat.le_refl _))
        · exact Or.inr (Or.inr (Nat.le_refl _))
        exact Or.inl rfl
      · rintro _ j (rfl|rfl) e
        · cases e.2
        have eq : 2*q=2*j := e.1
        exact ⟨a,Or.inl rfl,show q=j by omega⟩
      rintro _ _ _ (rfl|rfl) _ _ <;> rfl
    obtain ⟨it,win⟩ := it
    exact ⟨it,⟨b,win,⟨rfl,rfl⟩,rfl⟩,w _ rfl⟩

end
end GSH.Lanes
