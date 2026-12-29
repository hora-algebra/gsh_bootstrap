module

public import GSH.Lanes.Witness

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

theorem Route.chosen (d₀ : Route P B n m j q)
    (sel : Chosen (shift C base other) U P F D δ k j q post)
    (measured : A.Measured δ z) (large : p.L.d≤p.L.H)
    (far : reach k*δ<P.cost δ j)
    (from₀ : B.clock δ (move n m (P.time j))+base=P.cost δ j+other)
    (to₀ : B.clock δ (move n m (P.time q))+base=P.cost δ q+other) :
    ∃ it : Intervals 1,
      Chosen C U d₀.portion F it δ k 0 (q-j) (post.map (·-j)) := by
  have before := d₀.early
  have width := longEnough measured sel.selected.band before sel.live
  have paid : ∀ r, post.map (·-j)=some r → d₀.portion.Witness p.L.R p.L.d r (q-j) := by
    intro r eq
    cases post with
    | none => contradiction
    | some i =>
      change some (i-j)=some r at eq
      cases eq
      have hist : P.Witness p.L.R p.L.d i q := sel.receive.2
      exact d₀.witness hist (by have := hist.young;omega)
  obtain ⟨it,hist⟩ := justify (by omega : 0<q-j) paid
  refine ⟨it,⟨by omega,d₀.band sel.selected.band (by omega),GSH.Lanes.start F,?_⟩,Nat.le_refl _,hist⟩
  exact clear from₀ far sel.selected.clear

theorem Route.code (d₀ : Route P B n m j q) (post : Option Nat) :
    (post.map (·-j)).map d₀.portion.time=none ↔ post.map P.time=none := by
  cases post <;> simp

end
end GSH.Lanes
