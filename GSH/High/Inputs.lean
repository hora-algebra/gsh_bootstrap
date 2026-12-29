import GSH.High.Reader
import GSH.RowBounds.Bound
import GSH.Ordinary.Layout
import GSH.Avoider.High
import GSH.Avoider.DFirst

/-! Construction in the order of the quantifiers. In particular no stage,
report, geometry of a tile, or spacing parameter depends on the exponent. -/
set_option autoImplicit false
namespace GSH.High
open GSH.Avoider GSH.Scan GSH.Mix.Keys GSH.Mix.Runs GSH.Mix.Period
open GSH.Mix

variable {A M V : Type} {n k i j : Nat} {τ u v x y a t r : Int} {p q : Tier}
    {s z : Step} {F : Frame n τ k} {Z : Markers A F} {f h : Line A} {w b : Path}

theorem high_offers
    (late : ∀ {A M V : Type}, A → ∀ (T : Action A M V) (n : Nat) (l : List M),
      (∀ x, x∈l) → HasLate T n l.length) : Offers := by
  intro A M V pop ha hm hv T assoc add
  obtain ⟨a⟩ := pop
  obtain ⟨ml,hml⟩ := hm
  obtain ⟨xs,all⟩ := (Listed.prod (show Listed M from ⟨_,hml⟩) listBool)
  obtain ⟨n,large,B,ready⟩ := choose_table ⟨_,hml⟩ hv T assoc add xs all
  obtain ⟨D,⟨d⟩,hd,yes⟩ := late a T n ml hml
  obtain ⟨letters,al⟩ := ha
  have prim := listPrimary ⟨_,hml⟩ hv hd n xs.length
  obtain ⟨J⟩ := hasLayout (A:=A) (n:=n) (k:=letters.length) (τ:=Phases.product ml.length) ⟨letters,rfl,al⟩ prim
    (by omega) (Phases.prod_pos ml.length)
  have ranksA : Mix.Small (fun _ : A => True) letters.length :=
    ⟨letters,Nat.le_refl _,fun x _ => al x⟩
  let Z : Markers A J.toFrame := fun i =>
    Classical.choice (ranks ranksA (J.lev (i+1)).d)
  obtain ⟨Y⟩ := yes Z
  let K : Core T D n xs.length (Phases.product ml.length) letters.length :=
    ⟨J,Z,Y,B,rowsBound T Z xs all,d,ready⟩
  obtain ⟨C⟩ := Clock.make a ⟨letters,al⟩ K.J.toFrame.positive
  refine ⟨C.d.toNat,by unfold Thin.d; have := C.gp;omega,?_⟩
  intro m pos
  exact ⟨_,_,K.inputs C (C.d.toNat*m) _ (fun _ ok => C.high_of_avoid C.a pos ok)⟩

end GSH.High
