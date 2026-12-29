import GSH.RowBounds.Products

/-!
Row codes have one integer error in [−10,10], two sector bits,
a first-state bit, and two unrestricted letters. Hence the number
of possible rows is bounded independently of the number of tiers.
-/
set_option autoImplicit false
namespace GSH.RowBounds
open GSH.High

theorem errors : Small 21 (fun e : Int => -10≤e ∧ e≤10) := by
  refine ⟨(List.range 21).map (fun n : Nat => (n:Int)-10),by simp,?_⟩
  intro e he
  exact List.mem_map.mpr ⟨(e+10).toNat,List.mem_range.mpr (by omega),by omega⟩

end GSH.RowBounds

namespace GSH.High
open GSH.RowBounds

theorem rowsBound {n k : Nat} {τ : Int} {F : Frame n τ k} {A M V : Type}
    (T : Avoider.Action A M V) (Z : Markers A F) (l : List (M × Bool)) (all : ∀ x, x∈l) :
    RowsBound T Z l.length := by
  intro j f t pure s
  obtain ⟨u,good⟩ := model_exists pure
  obtain ⟨P⟩ := F.sectors
  let cls := fun c r => ∃ w : Witness Z j f t s, w.code T P=c ∧ piece T s w.g w.p=r
  have letters := Small.all l all
  have values := errors.prod ((Small.bool.prod Small.bool).prod
    (Small.bool.prod (letters.prod letters)))
  apply Small.weaken (n:=21*(2*2*(2*(l.length*l.length)))) _ (by unfold rowLimit;omega)
  apply values.codes (R:=cls)
  · rintro r ⟨y,b,a,z,e,g,p,v,h,k,c,run,full,eq⟩
    let w : Witness Z j f t s := ⟨a,y,e,z,g,p,v,b,h,k,c,run,full⟩
    exact ⟨w.code T P,⟨⟨h,k⟩,⟨trivial,trivial⟩,trivial,trivial,trivial⟩,w,rfl,eq⟩
  · rintro _ _ _ _ _ _ ⟨w,wc,rfl⟩ ⟨v,vc,rfl⟩
    exact w.inject T v P pure good (wc.trans vc.symm)

end GSH.High
